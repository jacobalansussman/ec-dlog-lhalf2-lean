#!/usr/bin/env python3
"""
Track 2 Experiment 2: EXACT finite-field verification on real elliptic curves E/F_p!
Implements:
1. Exact elliptic curve arithmetic and Stange elliptic net W_v(P, Q, D1) over F_p
   via confluent determinant / Ward's cyclic recurrence (zero floating point!).
2. Exact Kiltz Lemma 23.1 (FourFactorNet.lean):
   - Bezout root-free Gamma_P, Gamma_Q, Gamma_{P+Q}, beta_{P,1}, beta_{Q,1}
   - H_0(c, j, k) purely from 1D elliptic nets on E/F_p!
3. Exact H_1(c, k) = sum_{j=0}^{l-1} H_0(2c, 2j, 2k) and S_V(4c) = sum_{k=0}^{l-1} H_1(2c, 2k).
4. Exact hyperplane recovery of M and discrete log x from zeros of S_V on F_r^4!
5. Exact inspection of H_1(c, 0) (single sum of length l): does H_1 alone reveal x?
"""
import math

# --- Elliptic curve E: y^2 = x^3 + A*x + B over F_p ---
class EC:
    def __init__(self, p, A, B):
        self.p = p
        self.A = A % p
        self.B = B % p
        disc = (-16 * (4 * A**3 + 27 * B**2)) % p
        assert disc != 0, "Singular curve"

    def inv(self, x):
        return pow(x % self.p, self.p - 2, self.p)

    def add(self, P, Q):
        if P is None: return Q
        if Q is None: return P
        x1, y1 = P
        x2, y2 = Q
        p = self.p
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1 + self.A) * self.inv(2 * y1)) % p
        else:
            lam = ((y2 - y1) * self.inv(x2 - x1)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def neg(self, P):
        if P is None: return None
        return (P[0], (-P[1]) % self.p)

    def mul(self, k, P):
        if k < 0:
            return self.mul(-k, self.neg(P))
        R = None
        Q = P
        while k > 0:
            if k & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            k >>= 1
        return R

    def order_naive(self, P):
        R = P
        for k in range(1, self.p + 2 * math.isqrt(self.p) + 5):
            if R is None:
                return k
            R = self.add(R, P)
        raise ValueError("Order not found")

    def points(self):
        p = self.p
        pts = [None]
        for x in range(p):
            rhs = (x * x * x + self.A * x + self.B) % p
            if rhs == 0:
                pts.append((x, 0))
            elif pow(rhs, (p - 1) // 2, p) == 1:
                # Tonelli-Shanks or simple sqrt
                y = self.sqrt_mod(rhs)
                pts.append((x, y))
                pts.append((x, p - y))
        return pts

    def sqrt_mod(self, a):
        p = self.p
        a %= p
        if a == 0: return 0
        if p % 4 == 3:
            return pow(a, (p + 1) // 4, p)
        # Tonelli-Shanks
        q = p - 1
        s = 0
        while q % 2 == 0:
            q //= 2
            s += 1
        z = 2
        while pow(z, (p - 1) // 2, p) != p - 1:
            z += 1
        m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
        while t != 1:
            i = 1
            tmp = (t * t) % p
            while tmp != 1:
                tmp = (tmp * tmp) % p
                i += 1
            b = pow(c, 1 << (m - i - 1), p)
            m = i
            c = (b * b) % p
            t = (t * c) % p
            r = (r * b) % p
        return r


class EllipticNet:
    """
    Exact Stange elliptic net W_v(R_0, ..., R_{k-1}) over F_p for short Weierstrass y^2 = x^3 + Ax + B.
    Uses exact confluent Frobenius-Stickelberger / division polynomial base cases for ||v||_inf <= 2
    and Ward's cyclic recurrence sum_{cyc} W_{u+v} W_{u-v} W_w^2 = 0 (Kiltz Section 18.3).
    """
    def __init__(self, E, cols):
        self.E = E
        self.p = E.p
        self.cols = list(cols)
        self.k = len(cols)
        self.cache = {}
        # Verify columns are valid: nonzero, odd order > 1 (or 2y != 0), distinct x
        for i, R in enumerate(cols):
            assert R is not None and R[1] % self.p != 0
            for j in range(i + 1, self.k):
                assert cols[i][0] != cols[j][0], f"Col {i} and {j} have same x!"
        self._init_small()

    def _divpoly_val(self, n, P):
        """Standard division polynomial psi_n(P) for y^2 = x^3 + Ax + B."""
        p = self.p
        x, y = P
        A, B = self.E.A, self.E.B
        if n == 0: return 0
        if n == 1: return 1
        if n == 2: return (2 * y) % p
        if n == 3:
            return (3 * x**4 + 6 * A * x**2 + 12 * B * x - A**2) % p
        if n == 4:
            return (4 * y * (x**6 + 5 * A * x**4 + 20 * B * x**3 - 5 * A**2 * x**2 - 4 * A * B * x - 8 * B**2 - A**3)) % p
        raise NotImplementedError

    def _init_small(self):
        p = self.p
        k = self.k
        zero = (0,) * k
        self.cache[zero] = 0
        # Basis vectors e_i and e_i + e_j
        for i in range(k):
            e = [0] * k; e[i] = 1
            self.cache[tuple(e)] = 1
            e[i] = -1
            self.cache[tuple(e)] = (p - 1) % p
            e[i] = 2
            self.cache[tuple(e)] = self._divpoly_val(2, self.cols[i])
            e[i] = -2
            self.cache[tuple(e)] = (-self.cache[tuple([2 if t == i else 0 for t in range(k)])]) % p
            e[i] = 3
            self.cache[tuple(e)] = self._divpoly_val(3, self.cols[i])
            e[i] = -3
            self.cache[tuple(e)] = (-self.cache[tuple([3 if t == i else 0 for t in range(k)])]) % p
        for i in range(k):
            for j in range(i + 1, k):
                # W(e_i + e_j) = 1
                v = [0] * k; v[i] = 1; v[j] = 1
                self.cache[tuple(v)] = 1
                self.cache[tuple(-t for t in v)] = (p - 1) % p
                # W(e_i - e_j): W(e_i + e_j) W(e_i - e_j) = (x_j - x_i) W(e_i)^2 W(e_j)^2
                # Wait! Check sign in Stange / Zhang Eq. (eq:polar):
                # W_{u+v} W_{u-v} = (x(R_v) - x(R_u)) W_u^2 W_v^2!
                # Let's double check sign using sigma(z1+z2)sigma(z1-z2) = (wp(z2)-wp(z1))sigma(z1)^2 sigma(z2)^2!
                # At z2 -> 0: sigma(z1)^2 / sigma(z1)^2 = 1, wp(z2) ~ 1/z2^2, sigma(z2)^2 ~ z2^2 -> +1! YES!
                val_diff = (self.cols[j][0] - self.cols[i][0]) % p
                v = [0] * k; v[i] = 1; v[j] = -1
                self.cache[tuple(v)] = val_diff
                self.cache[tuple(-t for t in v)] = (-val_diff) % p
                # W(2e_i + e_j) using W_{u+v} W_{u-v} = (x(R_v) - x(R_u)) W_u^2 W_v^2
                # with u = e_i + e_j, v = e_i: u+v = 2e_i+e_j, u-v = e_j
                Rij = self.E.add(self.cols[i], self.cols[j])
                assert Rij is not None
                val_2i_j = ((self.cols[i][0] - Rij[0]) * 1 * 1) % p
                v = [0] * k; v[i] = 2; v[j] = 1
                self.cache[tuple(v)] = val_2i_j
                self.cache[tuple(-t for t in v)] = (-val_2i_j) % p
                # W(e_i + 2e_j) with u = e_i + e_j, v = e_j
                val_i_2j = ((self.cols[j][0] - Rij[0]) * 1 * 1) % p
                v = [0] * k; v[i] = 1; v[j] = 2
                self.cache[tuple(v)] = val_i_2j
                self.cache[tuple(-t for t in v)] = (-val_i_2j) % p
                # W(2e_i - e_j): u = e_i - e_j, v = e_i -> u+v = 2e_i-e_j, u-v = -e_j (W=-1)
                R_imj = self.E.add(self.cols[i], self.E.neg(self.cols[j]))
                assert R_imj is not None
                # W(2e_i - e_j) * (-1) = (x_i - x(R_i - R_j)) * W(e_i - e_j)^2 * 1
                val_2i_mj = (-(self.cols[i][0] - R_imj[0]) * val_diff * val_diff) % p
                v = [0] * k; v[i] = 2; v[j] = -1
                self.cache[tuple(v)] = val_2i_mj
                self.cache[tuple(-t for t in v)] = (-val_2i_mj) % p
                # W(-e_i + 2e_j): u = e_j - e_i, v = e_j -> u+v = 2e_j-e_i, u-v = -e_i
                val_mi_2j = (-(self.cols[j][0] - R_imj[0]) * val_diff * val_diff) % p
                v = [0] * k; v[i] = -1; v[j] = 2
                self.cache[tuple(v)] = val_mi_2j
                self.cache[tuple(-t for t in v)] = (-val_mi_2j) % p
        # Triple sums W(e_i + e_j + e_m) for k >= 3 using polar identity or Frobenius-Stickelberger:
        # W(e_i + e_j + e_m) * W(e_i + e_j - e_m) ... wait use Stange's exact formula for W(e1+e2+e3)!
        # Let u = e_i + e_j, v = e_m, w = e_i (Wait: cyclic relation on (e_i + e_j, e_m, e_i)? No, check Ward!)
        # Actually for 3 distinct points P1, P2, P3:
        # By Zhang Eq (eq:conf) / Frobenius-Stickelberger:
        # det [[1, x1, y1], [1, x2, y2], [1, x3, y3]] = sigma(z1+z2+z3) * prod_{i<j} sigma(z_i - z_j) / prod_i sigma(z_i)^3
        # Note: in W_v, A_j(1,1,1) = 2 - 3 = -1, B_{ij}(1,1,1) = 1.
        # sigma(z1-z2) sigma(z1+z2) = (x2-x1) sigma(z1)^2 sigma(z2)^2
        # => prod_{i<j} sigma(z_i - z_j) / prod_i sigma(z_i)^3
        #    = [prod_{i<j} (x_j - x_i) / sigma(z_i+z_j)] * prod_i sigma(z_i)
        # So det([[1,x1,y1],[1,x2,y2],[1,x3,y3]]) = W_{1,1,1} * prod_{i<j} (x_j - x_i)!
        # Wait: CHECK SIGN!
        # Let z1 -> 0: x1 = z1^-2, y1 = -z1^-3 (since 2y = -wp' = +2/z^3? Wait: wp(z) = z^-2 + ..., wp'(z) = -2 z^-3 => 2y = -wp' = +2 z^-3 => y = +z^-3!).
        # Let's check det with (1, z^-2, z^-3): row 1 has y1 = +z1^-3, cofactor of y1 is (x3 - x2).
        # Meanwhile sigma(z1+z2+z3) sigma(z1-z2) sigma(z1-z3) sigma(z2-z3) / (z1^3 sigma(z2)^3 sigma(z3)^3)
        # as z1->0: sigma(z2+z3) (-sigma(z2)) (-sigma(z3)) sigma(z2-z3) / (z1^3 sigma(z2)^3 sigma(z3)^3)
        # = + (x3 - x2) / z1^3 !! EXACT MATCH with +1 sign!!
        if k >= 3:
            for i in range(k):
                for j in range(i + 1, k):
                    for m in range(j + 1, k):
                        x1, y1 = self.cols[i]
                        x2, y2 = self.cols[j]
                        x3, y3 = self.cols[m]
                        # Handle all 4 sign choices (+, s2, s3) with s2, s3 in {+1, -1}
                        for s2 in (1, -1):
                            for s3 in (1, -1):
                                Y2 = y2 if s2 == 1 else (-y2) % p
                                Y3 = y3 if s3 == 1 else (-y3) % p
                                det = (x2 * Y3 - x3 * Y2 - x1 * (Y3 - Y2) + y1 * (x3 - x2)) % p
                                # Now relate det to W_{1, s2, s3}:
                                # det = sigma(z1 + s2 z2 + s3 z3) * sigma(z1 - s2 z2) sigma(z1 - s3 z3) sigma(s2 z2 - s3 z3) / (sigma(z1)^3 sigma(s2 z2)^3 sigma(s3 z3)^3)
                                # Note sigma(-z) = -sigma(z).
                                # W_{1, s2, s3} = sigma(z1 + s2 z2 + s3 z3) / (sigma(z1)^A1 sigma(z2)^A2 sigma(z3)^A3 sigma(z1+z2)^s2 sigma(z1+z3)^s3 sigma(z2+z3)^(s2*s3))
                                # Using sigma(z_a - z_b) sigma(z_a + z_b) = (x_b - x_a) sigma(z_a)^2 sigma(z_b)^2:
                                # Let's compute ratio = det / W_{1, s2, s3} explicitly!
                                # For (1, 1, 1): ratio = (x2 - x1)(x3 - x1)(x3 - x2)
                                # For (1, -1, 1):
                                #   sigma(z1+z2) sigma(z1-z3) sigma(-z2-z3) / (sigma(z1)^3 (-sigma(z2))^3 sigma(z3)^3)
                                #   = + sigma(z1+z2) sigma(z1-z3) sigma(z2+z3) / (sigma(z1)^3 sigma(z2)^3 sigma(z3)^3)
                                #   W_{1,-1,1} has A=(1, 3, 1)? Wait: A_a = 2 v_a^2 - v_a sum v.
                                #   sum v = 1-1+1 = 1 -> A1 = 1, A2 = 2 - (-1)(1) = 3, A3 = 1; B12 = -1, B13 = 1, B23 = -1!
                                #   So W_{1,-1,1} = sigma(z1-z2+z3) * sigma(z1+z2) sigma(z2+z3) / (sigma(z1) sigma(z2)^3 sigma(z3) sigma(z1+z3))
                                #   Ratio det / W = sigma(z1-z3) sigma(z1+z3) / (sigma(z1)^2 sigma(z3)^2) = (x3 - x1)!
                                # Let's verify ALL 4 cases cleanly via exact exponents:
                                # Wait: for (1, s2, s3):
                                # (1, 1, 1): ratio = (x2 - x1) * (x3 - x1) * (x3 - x2)
                                # (1, -1, 1): ratio = (x3 - x1)
                                # (1, 1, -1): ratio = (x2 - x1)  (check sign!)
                                # (1, -1, -1): ratio = -(x3 - x2) (check sign!)
                                if (s2, s3) == (1, 1):
                                    denom = ((x2 - x1) * (x3 - x1) * (x3 - x2)) % p
                                    val = (det * self.E.inv(denom)) % p
                                elif (s2, s3) == (-1, 1):
                                    denom = (x3 - x1) % p
                                    val = (det * self.E.inv(denom)) % p
                                elif (s2, s3) == (1, -1):
                                    # det has sigma(z1-z2) sigma(z1+z3) sigma(z2+z3) / (sigma1^3 sigma2^3 (-sigma3)^3)
                                    # = - sigma(z1-z2) sigma(z1+z3) sigma(z2+z3) / (sigma1^3 sigma2^3 sigma3^3)
                                    # sum v = 1 -> A=(1,1,3), B12=1, B13=-1, B23=-1
                                    # W = sigma(z1+z2-z3) sigma(z1+z3) sigma(z2+z3) / (sigma1 sigma2 sigma3^3 sigma(z1+z2))
                                    # det / W = - sigma(z1-z2) sigma(z1+z2) / (sigma1^2 sigma2^2) = -(x2 - x1)
                                    denom = (-(x2 - x1)) % p
                                    val = (det * self.E.inv(denom)) % p
                                else:  # (-1, -1)
                                    # det has sigma(z1+z2) sigma(z1+z3) sigma(-z2+z3) / (sigma1^3 (-sigma2)^3 (-sigma3)^3)
                                    # = - sigma(z1+z2) sigma(z1+z3) sigma(z2-z3) / (sigma1^3 sigma2^3 sigma3^3)
                                    # sum v = -1 -> A1 = 2 - (1)(-1) = 3, A2 = 2 - (-1)(-1) = 1, A3 = 1; B12=-1, B13=-1, B23=1
                                    # W = sigma(z1-z2-z3) sigma(z1+z2) sigma(z1+z3) / (sigma1^3 sigma2 sigma3 sigma(z2+z3))
                                    # det / W = - sigma(z2-z3) sigma(z2+z3) / (sigma2^2 sigma3^2) = -(x3 - x2)
                                    denom = (-(x3 - x2)) % p
                                    val = (det * self.E.inv(denom)) % p
                                v = [0] * k; v[i] = 1; v[j] = s2; v[m] = s3
                                self.cache[tuple(v)] = val
                                self.cache[tuple(-t for t in v)] = (-val) % p

    def _add_v(self, a, b): return tuple(x + y for x, y in zip(a, b))
    def _sub_v(self, a, b): return tuple(x - y for x, y in zip(a, b))
    def _neg_v(self, a): return tuple(-x for x in a)

    def _point_of(self, v):
        R = None
        for c, pt in zip(v, self.cols):
            if c != 0:
                R = self.E.add(R, self.E.mul(c, pt))
        return R

    def get(self, v):
        v = tuple(v)
        if v in self.cache:
            return self.cache[v]
        nv = self._neg_v(v)
        if nv in self.cache:
            val = (-self.cache[nv]) % self.p
            self.cache[v] = val
            return val
        # Choose a small parity vector b == v mod 2 with W_b != 0 and ||b||_inf <= 2
        # Try shifting each coordinate in {r, r-2, r+2} to get a cached nonzero b
        p = self.p
        par = tuple(x % 2 for x in v)
        # Prefer small b: par itself (if nonzero), or par with one coord shifted by -2 or +2
        candidates = []
        if any(par):
            candidates.append(par)
        for i in range(self.k):
            for delta in (2, -2):
                b = list(par)
                b[i] += delta
                candidates.append(tuple(b))
        # Use Ward's cyclic identity:
        # W_{u+w} W_{u-w} W_{e}^2 + W_{w+e} W_{w-e} W_{u}^2 + W_{e+u} W_{e-u} W_{w}^2 = 0
        # Wait: check signs in Ward's identity!
        # Let u' = (v + b)/2, w' = (v - b)/2, e = e_i (W(e) = 1).
        # Then u'+w' = v, u'-w' = b!
        # Ward: W_{u'+w'} W_{u'-w'} W_e^2 + W_{w'+e} W_{w'-e} W_{u'}^2 + W_{e+u'} W_{e-u'} W_{w'}^2 = 0
        # Since W_{e - u'} = -W_{u' - e}:
        # W_v W_b = W_{u'+e} W_{u'-e} W_{w'}^2 - W_{w'+e} W_{w'-e} W_{u'}^2 !
        # Double-check with u'=2e1, w'=e1, e=e1 -> v=3e1, b=e1:
        # W_3 W_1 = W_3 W_1 W_1^2 - W_2 W_0 W_2^2 = W_3 W_1 (trivial!).
        # Double-check with u'=2e1, w'=e1, e=e1 -> no, try u'=2, w'=1 doesn't reduce 3.
        # Try v=4e1, b=2e1 -> u'=3, w'=1: W_4 W_2 = W_4 W_2 W_1^2 - W_2 W_0 W_3^2 (trivial if e=e1 when b=2e1? Wait!)
        # For u'=2, w'=1, e=e1: u'+w'=3, u'-w'=1: u'+e = 3! Circular when u'+e == v!
        # Avoid circularity: pick e = e_j such that u'+e, u'-e, w'+e, w'-e all have STRICTLY smaller max-norm or sum-of-squares than v!
        # Actually if ||b||_inf <= 2 and ||v||_inf >= 3, then for ANY coord, |(v+b)/2| <= (|v|+2)/2 < |v| when |v|>=3,
        # and adding +-1 still gives <= (|v|+4)/2 < |v| when |v| >= 5!
        # For small |v| in {2, 3, 4}, we can also use polar identity directly:
        # W_{u+w} W_{u-w} = (x(R_w) - x(R_u)) W_u^2 W_w^2 whenever R_u, R_w != O and W_{u-w} != 0!
        # Wait: polar identity ALWAYS works when R_u != O, R_w != O, x(R_u) != x(R_w) and W_{u-w} != 0!
        # Let's check norm:
        max_v = max(abs(x) for x in v)
        if max_v <= 4:
            # Find u, w with u+w = v, ||u|| < ||v||, ||w|| < ||v||, R_u != O, R_w != O, W_{u-w} != 0
            # Try splitting v into u + w where u_i in {floor(v_i/2), ceil(v_i/2)} or e_j!
            best = self._compute_via_polar_or_ward(v)
            self.cache[v] = best
            return best

        # For max_v >= 5: standard halving with Ward's identity!
        for b in candidates:
            Wb = self.get(b)
            if Wb == 0:
                continue
            u = tuple((x + y) // 2 for x, y in zip(v, b))
            w = tuple((x - y) // 2 for x, y in zip(v, b))
            e = [0] * self.k; e[0] = 1; e = tuple(e)
            # Check no circularity
            children = [self._add_v(u, e), self._sub_v(u, e), w, self._add_v(w, e), self._sub_v(w, e), u]
            if v in children or nv in children:
                continue
            num = (self.get(self._add_v(u, e)) * self.get(self._sub_v(u, e)) * pow(self.get(w), 2, p)
                   - self.get(self._add_v(w, e)) * self.get(self._sub_v(w, e)) * pow(self.get(u), 2, p)) % p
            val = (num * self.E.inv(Wb)) % p
            self.cache[v] = val
            return val
        raise RuntimeError(f"Could not evaluate W_{v}")

    def _compute_via_polar_or_ward(self, v):
        p = self.p
        nv = self._neg_v(v)
        norm_v = sum(x * x for x in v)
        # Try u = v - e_j, w = e_j (so u+w = v, u-w = v - 2e_j) or halving
        splits = []
        for j in range(self.k):
            if v[j] != 0:
                sgn = 1 if v[j] > 0 else -1
                e = tuple(sgn if t == j else 0 for t in range(self.k))
                u = self._sub_v(v, e)
                splits.append((u, e))
        # Also try half splits
        u_half = tuple(x // 2 for x in v)
        w_half = tuple(x - y for x, y in zip(v, u_half))
        splits.append((u_half, w_half))

        for u, w in splits:
            diff = self._sub_v(u, w)
            if sum(x*x for x in u) >= norm_v or sum(x*x for x in w) >= norm_v or sum(x*x for x in diff) >= norm_v:
                continue
            Ru = self._point_of(u)
            Rw = self._point_of(w)
            if Ru is None or Rw is None:
                continue
            Wd = self.get(diff)
            if Wd == 0:
                continue
            Wu = self.get(u)
            Ww = self.get(w)
            num = ((Rw[0] - Ru[0]) * Wu * Wu * Ww * Ww) % p
            return (num * self.E.inv(Wd)) % p

        # Fallback: try Ward with any unit e_j and small b
        par = tuple(x % 2 for x in v)
        for j in range(self.k):
            e = tuple(1 if t == j else 0 for t in range(self.k))
            for delta_idx in range(self.k):
                for delta in (0, 2, -2):
                    b = list(par)
                    b[delta_idx] += delta
                    b = tuple(b)
                    if sum(x*x for x in b) >= norm_v:
                        continue
                    u = tuple((x + y) // 2 for x, y in zip(v, b))
                    w = tuple((x - y) // 2 for x, y in zip(v, b))
                    children = [self._add_v(u, e), self._sub_v(u, e), w, self._add_v(w, e), self._sub_v(w, e), u]
                    if any(sum(x*x for x in ch) >= norm_v for ch in children):
                        continue
                    Wb = self.get(b)
                    if Wb == 0:
                        continue
                    num = (self.get(self._add_v(u, e)) * self.get(self._sub_v(u, e)) * pow(self.get(w), 2, p)
                           - self.get(self._add_v(w, e)) * self.get(self._sub_v(w, e)) * pow(self.get(u), 2, p)) % p
                    return (num * self.E.inv(Wb)) % p
        raise RuntimeError(f"Small split failed for v={v}")


# --- Find a real elliptic curve E/F_p with prime order l and auxiliary point T_r of prime order r ---
def find_curve(l_target, r_target):
    # Find prime p with E/F_p having #E(F_p) = l * r (so both P of order l and T_r of order r live in E(F_p)!)
    # Check p near l*r or small multiple
    for p in range(max(101, l_target * r_target), 5000):
        # primality check
        if any(p % d == 0 for d in range(2, math.isqrt(p) + 1)):
            continue
        if p == l_target or p == r_target:
            continue
        for A in range(1, 20):
            for B in range(1, 20):
                if (-16 * (4 * A**3 + 27 * B**2)) % p == 0:
                    continue
                E = EC(p, A, B)
                pts = E.points()
                N = len(pts)
                if N % (l_target * r_target) == 0:
                    # Find P of exact order l_target and Tr of exact order r_target
                    P = None
                    Tr = None
                    for pt in pts[1:]:
                        candP = E.mul(N // l_target, pt)
                        if candP is not None and E.mul(l_target, candP) is None:
                            P = candP
                        candT = E.mul(N // r_target, pt)
                        if candT is not None and E.mul(r_target, candT) is None:
                            Tr = candT
                        if P is not None and Tr is not None:
                            return E, N, P, Tr
    raise RuntimeError("No curve found")

def egcd(a, b):
    if b == 0: return a, 1, 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y

def bezout_recover(p, m, n, r1, r2):
    g, a, b = egcd(m, n)
    assert g == 1
    def zpow(base, exp):
        if exp >= 0: return pow(base, exp, p)
        return pow(pow(base, p - 2, p), -exp, p)
    return (zpow(r1, a) * zpow(r2, b)) % p

def find_a0_b0(l):
    for a0 in range(l):
        for b0 in range(l):
            if (a0 * a0 + b0 * b0 + 1) % l == 0:
                return a0, b0
    raise RuntimeError

def run_exact_fp_test(l=7, r=5, x_secret=3):
    print(f"=== EXACT F_p TEST: l={l}, r={r}, secret x={x_secret} ===")
    E, N, P, Tr = find_curve(l, r)
    p = E.p
    Q = E.mul(x_secret, P)
    D1 = E.mul(l, Tr)
    print(f"Curve E/F_{p}: y^2 = x^3 + {E.A}x + {E.B}, #E(F_p) = {N} (divisible by {l}*{r})")
    print(f"P={P}, Q=[{x_secret}]P={Q}, Tr={Tr}, D1=[{l}]Tr={D1}")

    net = EllipticNet(E, [P, Q, D1])
    # Sanity check: W_v == 0 <=> R_v == O for a grid of small vectors
    for a in range(-3, 4):
        for b in range(-3, 4):
            for c in range(-2, 3):
                val = net.get((a, b, c))
                pt = net._point_of((a, b, c))
                assert (val == 0) == (pt is None), f"Net mismatch at {(a,b,c)}: val={val}, pt={pt}"
    print("EllipticNet sanity check PASSED (W_v == 0 <=> R_v == O on 7x7x5 grid)!")

    # Compute Gamma_P, Gamma_Q, Gamma_{P+Q} via Kiltz Lemma 23.1 (FourFactorNet.lean!)
    # For B in {P, Q, P+Q}: Gamma_B^(l+2j) = W_j(B) / W_{l+j}(B) for j=1,2
    def compute_Gamma(vecB):
        def scale(j): return tuple(j * t for t in vecB)
        r1 = (net.get(scale(1)) * E.inv(net.get(scale(l + 1)))) % p
        r2 = (net.get(scale(2)) * E.inv(net.get(scale(l + 2)))) % p
        G = bezout_recover(p, l + 2, l + 4, r1, r2)
        assert pow(G, l + 2, p) == r1 and pow(G, l + 4, p) == r2
        return G

    GP = compute_Gamma((1, 0, 0))
    GQ = compute_Gamma((0, 1, 0))
    GPQ = compute_Gamma((1, 1, 0))
    G_delta = (GPQ * E.inv(GP) * E.inv(GQ)) % p
    print(f"Gamma_P={GP}, Gamma_Q={GQ}, Gamma_{{P+Q}}={GPQ}")

    # Compute beta_{P,1} and beta_{Q,1} via Kiltz Eq. (23.3):
    # beta_{B,1}^l = 1 / (Gamma_B^l * W_{l,1}(B, D1))
    # beta_{B,1}^r = (W_{1,1} * W_{0,1+r}) / (W_{1,1+r} * W_{0,1})
    def compute_beta(is_Q, GB):
        def idx(i, j): return (0, i, j) if is_Q else (i, 0, j)
        u1 = E.inv((pow(GB, l, p) * net.get(idx(l, 1))) % p)
        u2 = ((net.get(idx(1, 1)) * net.get(idx(0, 1 + r))) * E.inv((net.get(idx(1, 1 + r)) * net.get(idx(0, 1))) % p)) % p
        beta = bezout_recover(p, l, r, u1, u2)
        assert pow(beta, l, p) == u1 and pow(beta, r, p) == u2
        return beta

    beta_P = compute_beta(False, GP)
    beta_Q = compute_beta(True, GQ)
    print(f"beta_P={beta_P}, beta_Q={beta_Q}")

    # Build isotropic plane basis e1, e2, d1, d2 (Kiltz Section 16 / FourFactorNet.lean)
    a0, b0 = find_a0_b0(l)
    inv2 = (l + 1) // 2
    e1 = [1, 0, a0, b0]
    e2 = [0, 1, (-b0) % l, a0]
    d1 = [(inv2 * t) % l for t in [1, 0, -a0, -b0]]
    d2 = [(inv2 * t) % l for t in [0, 1, b0, -a0]]
    print(f"a0={a0}, b0={b0}, inv2={inv2}")

    def zpow(base, exp):
        if exp >= 0: return pow(base, exp, p)
        return pow(E.inv(base), -exp, p)

    # H0(c_vec, j, k) via Kiltz Eq. (23.2)-(23.4) (FourFactorNet.lean!)
    def H0(c_vec, j, k):
        a = [j * e1[i] + k * e2[i] for i in range(4)]
        b = [j * d2[i] - k * d1[i] for i in range(4)]
        aa = sum(x * x for x in a)
        bb = sum(x * x for x in b)
        ab = sum(x * y for x, y in zip(a, b))
        assert aa % l == 0 and bb % l == 0 and ab % l == 0
        prod = 1
        for i in range(4):
            wi = net.get((a[i], b[i], c_vec[i]))
            if wi == 0:
                return 0
            bi_fac = (zpow(beta_P, a[i] * c_vec[i]) * zpow(beta_Q, b[i] * c_vec[i])) % p
            prod = (prod * wi * bi_fac) % p
        root_free = (zpow(GP, aa // l) * zpow(GQ, bb // l) * zpow(G_delta, ab // l)) % p
        return (prod * root_free) % p

    # Test S_V(4*z) = sum_{k=0}^{l-1} sum_{j=0}^{l-1} H0(4*z, 2j, 4k) on all z in F_r^4!
    # Wait: simplify! Since (j, k) -> (2j, 4k) is a bijection mod l, sum_{j,k in [0,l)} H0(z, j, k)
    # (note: H0(z, j, k) is periodic mod l in (j, k) by Kiltz Lemma 23.1!)
    # Let's FIRST verify periodicity of H0(c, j, k) in j and k mod l!
    test_c = (1, 2, 1, 3)
    for j in range(3):
        for k in range(3):
            v1 = H0(test_c, j, k)
            v2 = H0(test_c, j + l, k)
            v3 = H0(test_c, j, k + l)
            assert v1 == v2 == v3, f"Periodicity failed! {v1}, {v2}, {v3}"
    print("H0(c, j, k) periodicity mod l VERIFIED EXACTLY in F_p!!")

    # Now compute S_V(z) = sum_{j,k=0}^{l-1} H0(z, j, k) and H_1(z) = sum_{j=0}^{l-1} H0(z, j, 0) on F_r^4!
    zeros_SV = []
    zeros_H1 = []
    for z0 in range(r):
        for z1 in range(r):
            for z2 in range(r):
                for z3 in range(r):
                    z = (z0, z1, z2, z3)
                    s_h1 = 0
                    s_sv = 0
                    for k in range(l):
                        row_sum = 0
                        for j in range(l):
                            row_sum = (row_sum + H0(z, j, k)) % p
                        if k == 0:
                            s_h1 = row_sum
                        s_sv = (s_sv + row_sum) % p
                    if s_sv == 0:
                        zeros_SV.append(z)
                    if s_h1 == 0:
                        zeros_H1.append(z)

    # Expected size of union of 4 independent hyperplanes in F_r^4:
    # r^4 - (r-1)^4 = 625 - 256 = 369 for r=5!
    expected_union = r**4 - (r - 1)**4
    print(f"ZERO SET OF S_V on F_{r}^4: {len(zeros_SV)} zeros (expected r^4-(r-1)^4 = {expected_union})!")
    print(f"ZERO SET OF H_1 (single sum!) on F_{r}^4: {len(zeros_H1)} zeros!")

    # Find hyperplanes inside zeros_SV!
    zeros_set = set(zeros_SV)
    normals = []
    # Enumerate projective normals w in F_r^4 (first nonzero entry = 1)
    for w0 in range(r):
        for w1 in range(r):
            for w2 in range(r):
                for w3 in range(r):
                    w = (w0, w1, w2, w3)
                    first_nz = next((t for t in w if t != 0), 0)
                    if first_nz != 1:
                        continue
                    ok = True
                    for z0 in range(r):
                        for z1 in range(r):
                            for z2 in range(r):
                                for z3 in range(r):
                                    if (w0*z0 + w1*z1 + w2*z2 + w3*z3) % r == 0:
                                        if (z0, z1, z2, z3) not in zeros_set:
                                            ok = False
                                            break
                                if not ok: break
                            if not ok: break
                        if not ok: break
                    if ok:
                        normals.append(w)
    print(f"Recovered {len(normals)} projective hyperplane normals mod {r} from S_V: {normals}")

    # Check if H_1 (single sum!) contains ANY hyperplanes!
    zeros_h1_set = set(zeros_H1)
    h1_normals = []
    for w0 in range(r):
        for w1 in range(r):
            for w2 in range(r):
                for w3 in range(r):
                    w = (w0, w1, w2, w3)
                    first_nz = next((t for t in w if t != 0), 0)
                    if first_nz != 1:
                        continue
                    ok = all((z0, z1, z2, z3) in zeros_h1_set
                             for z0 in range(r) for z1 in range(r) for z2 in range(r) for z3 in range(r)
                             if (w0*z0 + w1*z1 + w2*z2 + w3*z3) % r == 0)
                    if ok:
                        h1_normals.append(w)
    print(f"Hyperplanes inside H_1 (single sum!) zero set mod {r}: {h1_normals}")

    # Verify recovered normals match the true Minkowski basis M of Lambda_x!
    # Find Minkowski basis M of Lambda_x directly (brute force vectors of norm^2 = l in Lambda_x)
    u = [(e1[i] + x_secret * d2[i]) % l for i in range(4)]
    v = [(e2[i] - x_secret * d1[i]) % l for i in range(4)]
    rad = math.isqrt(l)
    short_vecs = []
    for m0 in range(-rad, rad + 1):
        for m1 in range(-rad, rad + 1):
            for m2 in range(-rad, rad + 1):
                for m3 in range(-rad, rad + 1):
                    if m0*m0 + m1*m1 + m2*m2 + m3*m3 == l:
                        if (m0*u[0] + m1*u[1] + m2*u[2] + m3*u[3]) % l == 0 and \
                           (m0*v[0] + m1*v[1] + m2*v[2] + m3*v[3]) % l == 0:
                            short_vecs.append((m0, m1, m2, m3))
    # Projective reduction mod r of short_vecs
    true_proj = set()
    for m in short_vecs:
        mr = tuple(t % r for t in m)
        fnz = next((t for t in mr if t != 0), 0)
        inv_fnz = pow(fnz, r - 2, r)
        true_proj.add(tuple((t * inv_fnz) % r for t in mr))
    print(f"True Minkowski basis rows (projective mod {r}): {sorted(true_proj)}")
    assert set(normals) == true_proj, "MISMATCH WITH TRUE MINKOWSKI BASIS!"
    print("EXACT MATCH BETWEEN S_V ZERO HYPERPLANES IN F_p AND TRUE MINKOWSKI BASIS M!!")

if __name__ == "__main__":
    run_exact_fp_test(l=7, r=5, x_secret=3)
    print()
    run_exact_fp_test(l=11, r=5, x_secret=4)
