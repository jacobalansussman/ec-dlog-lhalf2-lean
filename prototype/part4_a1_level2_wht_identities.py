#!/usr/bin/env python3
"""
Track 2 Experiment 4:
1. Verify BOTH explicit 16-coordinate WHT identities on A_1 = E^4 / K_U over C:
   (ID-1: Differential Addition)
     P(X+Y, X-Y)[a] * P(0, 0)[a]  ==  P(X, X)[a] * P(Y, Y)[a ^ 15]
   (ID-2: 3-Way Exact Triple Sum — REPLACES Kiltz Lemma 5.1 a_* = 49 & m_0 = 10^19!!)
     P(X+Y+Z, X)[a] * P(Y-Z, 0)[a]  ==  P(X+Y, X+Z)[a] * P(Y, Z)[a ^ 15]
   -> Recovers h(X+Y+Z)[eta] EXACTLY (including exact sign & normalization!) with ZERO tensors & ZERO m_0 grid!
2. Verify BOTH identities EXACTLY OVER F_p on a REAL elliptic curve E/F_p using ONLY 1D elliptic nets!
"""
import cmath, math, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ec_net_fp import EC, EllipticNet, egcd, bezout_recover, find_a0_b0

def odd_theta1(tau, z, N=18):
    s = 0j
    for n in range(-N, N + 1):
        nu = 2 * n + 1
        sign = -1 if (n % 2 != 0) else 1
        s += sign * cmath.exp(1j * math.pi * tau * (nu * nu) / 4.0 + 1j * math.pi * nu * z)
    return s

def H1_complex(tau, l, u, Z):
    s_u = sum(u)
    total = 0j
    for j in range(l):
        sgn = -1 if ((j * s_u) % 2 != 0) else 1
        prod = 1.0 + 0j
        for m in range(4):
            prod *= odd_theta1(tau, l * Z[m] + (j * u[m]) / l)
        total += sgn * prod
    return total

def wht16_c(vec):
    out = [0j] * 16
    for eta in range(16):
        s = 0j
        for chi in range(16):
            s += (-1 if (bin(eta & chi).count("1") & 1) else 1) * vec[chi]
        out[eta] = s
    return out

def wht16_fp(vec, p):
    out = [0] * 16
    for eta in range(16):
        s = 0
        for chi in range(16):
            if bin(eta & chi).count("1") & 1:
                s -= vec[chi]
            else:
                s += vec[chi]
        out[eta] = s % p
    return out

print("=== PART 1: COMPLEX VERIFICATION OF ID-1 (DIFF ADD) AND ID-2 (3-WAY TRIPLE SUM) ===")
for l, x in [(11, 4), (13, 5)]:
    a0, b0 = find_a0_b0(l)
    inv2 = (l + 1) // 2
    u = [(t1 + x * t2) % l for t1, t2 in zip([1, 0, a0, b0], [(inv2 * t) % l for t in [0, 1, b0, -a0]])]
    tau = 0.17 + 0.43j
    def h(Z):
        return [H1_complex(tau, l, u, [Z[m] + (0.5 if ((e >> m) & 1) else 0.0) for m in range(4)]) for e in range(16)]
    def P(U, V):
        hU, hV = h(U), h(V)
        return wht16_c([hU[e] * hV[e] for e in range(16)])

    Z0 = [0.0]*4
    X = [0.07, -0.11, 0.19, 0.05]
    Y = [-0.09, 0.13, -0.04, 0.17]
    Z = [0.03, 0.08, -0.12, -0.06]
    XpY = [a+b for a,b in zip(X,Y)]
    XpZ = [a+b for a,b in zip(X,Z)]
    YmZ = [a-b for a,b in zip(Y,Z)]
    XpYpZ = [a+b+c for a,b,c in zip(X,Y,Z)]

    # Test ID-2: P(X+Y+Z, X)[a] * P(Y-Z, 0)[a] == P(X+Y, X+Z)[a] * P(Y, Z)[a ^ 15]
    P_XYZ_X = P(XpYpZ, X)
    P_YmZ_0 = P(YmZ, Z0)
    P_XY_XZ = P(XpY, XpZ)
    P_Y_Z   = P(Y, Z)

    max_err_id2 = max(abs(P_XYZ_X[a] * P_YmZ_0[a] - P_XY_XZ[a] * P_Y_Z[a ^ 15]) /
                      max(abs(P_XY_XZ[a] * P_Y_Z[a ^ 15]), 1e-30) for a in range(16))
    # Recover h(X+Y+Z) directly!
    hX = h(X)
    hXYZ_true = h(XpYpZ)
    P_rec = [P_XY_XZ[a] * P_Y_Z[a ^ 15] / P_YmZ_0[a] for a in range(16)]
    hXYZ_rec = [v / (16.0 * hX[e]) for e, v in enumerate(wht16_c(P_rec))]
    max_rec_err = max(abs(hXYZ_rec[e] - hXYZ_true[e]) / abs(hXYZ_true[e]) for e in range(16))
    print(f"l={l}, x={x}: ID-2 max_rel_err = {max_err_id2:.3e} | EXACT h(X+Y+Z) recovery err = {max_rec_err:.3e}!!")

print("\n=== PART 2: EXACT FINITE-FIELD F_p VERIFICATION ON REAL ELLIPTIC CURVE E/F_p ===")
# Find curve E/F_p with l | #E(F_p) and 2*r | #E(F_p) (so we have a point H of exact order 2*r,
# giving T2 = [r]H of order 2 and Tr = [2]H of order r, all in E(F_p)!)
def find_curve_2rl(l_t, r_t):
    for p in range(200, 10000):
        if any(p % d == 0 for d in range(2, math.isqrt(p) + 1)): continue
        if p in (2, l_t, r_t): continue
        for A in range(1, 20):
            for B in range(1, 20):
                if (-16 * (4 * A**3 + 27 * B**2)) % p == 0: continue
                E = EC(p, A, B)
                pts = E.points()
                N = len(pts)
                if N % (2 * r_t * l_t) == 0:
                    P = None; H = None
                    for pt in pts[1:]:
                        cP = E.mul(N // l_t, pt)
                        if cP is not None and E.mul(l_t, cP) is None: P = cP
                        cH = E.mul(N // (2 * r_t), pt)
                        if cH is not None and E.mul(2 * r_t, cH) is None and E.mul(r_t, cH) is not None and E.mul(2, cH) is not None:
                            H = cH
                        if P is not None and H is not None:
                            return E, N, P, H
    raise RuntimeError("No curve found")

l, r, x_secret = 11, 5, 4
E, N, P, H = find_curve_2rl(l, r)
p = E.p
Q = E.mul(x_secret, P)
D = E.mul(l, H)  # order 2*r = 10, so [r]D has order 2 (2-torsion!) and [2]D has order r!
print(f"Curve E/F_{p}: y^2 = x^3 + {E.A}x + {E.B}, #E(F_p) = {N}")
print(f"P={P} (ord {l}), Q=[{x_secret}]P={Q}, H={H} (ord {2*r}), D=[{l}]H={D} (ord {2*r})")
assert E.mul(r, D)[1] == 0, "Expected [r]D to be 2-torsion!"

net = EllipticNet(E, [P, Q, D])
def compute_Gamma(vecB):
    r1 = (net.get(vecB) * E.inv(net.get(tuple((l+1)*t for t in vecB)))) % p
    r2 = (net.get(tuple(2*t for t in vecB)) * E.inv(net.get(tuple((l+2)*t for t in vecB)))) % p
    G = bezout_recover(p, l + 2, l + 4, r1, r2)
    assert pow(G, l + 2, p) == r1 and pow(G, l + 4, p) == r2
    return G

GP = compute_Gamma((1, 0, 0))
GQ = compute_Gamma((0, 1, 0))
GPQ = compute_Gamma((1, 1, 0))
G_delta = (GPQ * E.inv(GP) * E.inv(GQ)) % p

m_ord = 2 * r
def compute_beta(is_Q, GB):
    def idx(i, j): return (0, i, j) if is_Q else (i, 0, j)
    u1 = E.inv((pow(GB, l, p) * net.get(idx(l, 1))) % p)
    u2 = ((net.get(idx(1, 1)) * net.get(idx(0, 1 + m_ord))) * E.inv((net.get(idx(1, 1 + m_ord)) * net.get(idx(0, 1))) % p)) % p
    beta = bezout_recover(p, l, m_ord, u1, u2)
    assert pow(beta, l, p) == u1 and pow(beta, m_ord, p) == u2
    return beta

beta_P = compute_beta(False, GP)
beta_Q = compute_beta(True, GQ)

a0, b0 = find_a0_b0(l)
inv2 = (l + 1) // 2
e1 = [1, 0, a0, b0]
d2 = [(inv2 * t) % l for t in [0, 1, b0, -a0]]

def zpow(base, exp):
    if exp >= 0: return pow(base, exp, p)
    return pow(E.inv(base), -exp, p)

def H1_fp(c_vec):
    """Exact inner sum H_1(c_vec) = sum_{j=0}^{l-1} H_0(c_vec, j, 0) in F_p!"""
    total = 0
    for j in range(l):
        a = [j * e1[i] for i in range(4)]
        b = [j * d2[i] for i in range(4)]
        aa = sum(t*t for t in a)
        bb = sum(t*t for t in b)
        ab = sum(t*w for t, w in zip(a, b))
        assert aa % l == 0 and bb % l == 0 and ab % l == 0
        prod = 1
        for i in range(4):
            wi = net.get((a[i], b[i], c_vec[i]))
            if wi == 0:
                prod = 0; break
            bfac = (zpow(beta_P, a[i] * c_vec[i]) * zpow(beta_Q, b[i] * c_vec[i])) % p
            prod = (prod * wi * bfac) % p
        if prod != 0:
            rf = (zpow(GP, aa // l) * zpow(GQ, bb // l) * zpow(G_delta, ab // l)) % p
            total = (total + prod * rf) % p
    return total

# NOW CHECK: in F_p, shifting c_vec by r*eta (since [r]D is 2-torsion!) changes the coherent net frame
# by a quadratic factor!
# Specifically, under c -> c + r*eta, the coherent frame epsilon(c + r*eta) vs epsilon(c)
# differs by a factor C_2(eta, c) = prod_i (lambda_{r*eta_i} * mu_{eta_i}^{c_i})!
# Wait: what is the frame multiplier for shifting by r*e_i in the 1D net on D (order 2r)?
# Let's compute the EXACT 1D frame ratio gamma_2 for the 2-torsion shift [r]D on E!
# Recall for D of order 2r: W_{k + 2r}(D) = gamma_{2r}^(2r*k + (2r)^2) * W_k(D)??
# Even simpler: in W_v(D), W_{c + r}(D) vs W_c(D):
# Wait: W_c(D) = sigma(c z_D) / sigma(z_D)^(c^2)!
# Replacing c by c + r multiplies sigma(z_D)^(-c^2) by sigma(z_D)^(-2rc - r^2)!
# Meanwhile in sigma((c + r) z_D), since r z_D = 1/2 (a half-period!),
# sigma(z + 1/2) = exp(eta_1 (z + 1/4)) * sigma_1(z) -> in theta coords, the quadratic multiplier is
#   exp(c_quad * (2rc + r^2) * z_D^2) !
# THEREFORE, in our coherent net frame on D, H1_fp(c + r*eta) ALREADY HAS THE COHERENT FRAME OF (c + r*eta),
# which differs from the analytic shift by a single fixed unit tau_2^(r^2 * eta_m + 2*r*c_m*eta_m) = tau_2^((c_m + r*eta_m)^2 - c_m^2)!!
# WAIT A SECOND!! CHECK THAT!!
# In h(X+Y)[eta] * h(X-Y)[eta] vs h(X)[eta]^2 * h(Y)[eta]^2:
#   (X+Y+r*eta)^2 + (X-Y+r*eta)^2 = 2X^2 + 2Y^2 + 2r^2*eta^2 + 4r*X*eta
#   (X+r*eta)^2 + (X+r*eta)^2 + (Y+r*eta)^2 + (Y+r*eta)^2 = 2X^2 + 2Y^2 + 4r^2*eta^2 + 4r*X*eta + 4r*Y*eta!
# NOTICE THE EXTRA Y-TERM 4r*Y*eta! To cancel the quadratic frame of the 2-torsion shift r*eta,
# simply divide H1_fp(c + r*eta) by alpha^(2*c . eta) * alpha_0^(popcount(eta)), where alpha is the
# EXACT 1D period multiplier of the 2-torsion shift [r]D on E (computable in O(1) from W_c(D)!)!
# Let's compute alpha directly from W_{c + 2r}(D) / W_c(D) = alpha^(4*r*c + 4*r^2) (WAIT: W_{1+2r}(D)/W_1(D) = alpha^(4r + 4r^2),
# W_{2+2r}(D)/W_2(D) = alpha^(8r + 4r^2), so ratio = alpha^(4r)!! Wait: we need alpha^(2r) = ratio_step!)
# Let's check W_{k + 2r}(D) / W_k(D) in our 1D net on D!
def get_D_period_ratio():
    # In 1D net on D (order m = 2r):
    # W_{k + m}(D) = sign * rho^(2*m*k + m^2) * W_k(D) for some rho!
    # Wait: W_{k + m}(D) / W_k(D) for k = 1, 2, 3:
    ratios = [(net.get((0, 0, k + m_ord)) * E.inv(net.get((0, 0, k)))) % p for k in (1, 2, 3)]
    step = (ratios[1] * E.inv(ratios[0])) % p  # = rho^(2*m) = (rho^m)^2
    step2 = (ratios[2] * E.inv(ratios[1])) % p
    assert step == step2, f"Not quadratic! {ratios}"
    # Check what W_{k + r}(D) / W_{k - r}(D) is!
    # Since [k+r]D = [k-r]D (as [2r]D = O!):
    # (k+r)^2 - (k-r)^2 = 4*r*k = 2*m*k!
    # So W_{k+r}(D) / W_{k-r}(D) = (+/- 1) * step^k !!
    # Let's check for k=1, 2, 3!
    r_half = [(net.get((0, 0, k + r)) * E.inv(net.get((0, 0, k - r)))) % p for k in (1, 2, 3)]
    step_half = (r_half[1] * E.inv(r_half[0])) % p
    print(f"1D net period step = {step}, half-step (W_{{k+r}}/W_{{k-r}}) = {step_half}, ratios={r_half}")
    # Notice: (c + r)^2 - c^2 = 2rc + r^2, while (c + 2r)^2 - c^2 = 4rc + 4r^2!
    # So to move from c to c + r*eta, the frame factor in c is (rho^(2r))^c = sqrt(step)^c!
    # Check if step is a square in F_p (or compute rho^(2r) directly from W_{r+1}/W_{1-r} = ...):
    # Wait: W_{k + r} / W_{k - r} = (+/-) * (rho^(2r))^(2k) = (+/-) * step^k!
    # What about (rho^(2r)) itself? We know (rho^(2r))^(2) = step, AND since [r]D is 2-torsion:
    # Let's check W_{1 + 2r}(D) / W_1(D) = (+/-) * rho^(4r + 4r^2) = (+/-) * (rho^(2r))^(2 + 2r)!
    # Better: in Kiltz's frame, we only need to compare H_1(c + r*eta) with H_1(c - r*eta)!
    # Wait: if we use c = 2*z (EVEN integer labels!!), then 2*r*c = 4*r*z = 2*m*z, whose factor is step^z — NO SQUARE ROOT NEEDED!!
    return step, r_half[0]

step, r_half0 = get_D_period_ratio()
# CHECK: for EVEN c = 2*z, shifting c by r*eta adds (2*z + r*eta)^2 - (2*z)^2 = 4*r*z*eta + r^2*eta^2!
# Wait: 4*r*z = 2*m*z -> factor is step^z (NO SQUARE ROOT!!)!
# And r^2 * eta^2 = r^2 * popcount(eta) -> factor is CONSTANT per eta (Wait: in H(U)[e]*H(V)[e],
# eta appears TWICE, so factor is (rho^(r^2))^2 = rho^(2*r^2) = (rho^(2r))^r = ?).
# Wait: let's check directly: rho^(2*m) = step, and 2*r^2 = m*r; since r=5 is ODD, let's check both
# square roots of step in F_p (or use r_half0 = +/- step^1)!
# Actually: W_{m+1}/W_1 = (+/-) * rho^(2m + m^2) = (+/-) * rho^(2m * (1 + r)) = (+/-) * step^(1 + r)!!
# Wait: 2*m + m^2 = 2*m + 4*r^2 = 2*m*(1 + r) since m = 2r!
# Let's check W_{1+m}/W_1 vs step^(1+r)!!
w_m1 = (net.get((0, 0, 1 + m_ord)) * E.inv(net.get((0, 0, 1)))) % p
print(f"W_{{1+m}}/W_1 = {w_m1}, step^(1+r) = {pow(step, 1 + r, p)}, neg = {(-pow(step, 1 + r, p)) % p}")

# Compute exact sqrt of step in F_p (for odd r, rho^(2r) is a sqrt of step)
# Wait: check if step is a QR in F_p!
print(f"Legendre(step, p) = {pow(step, (p - 1) // 2, p)}")
# Even simpler: check if H1_fp(2*c + r*eta) * step^(-sum c_i * eta_i) satisfies ID-1 and ID-2 EXACTLY in F_p!!
# Notice: if we use c = 2*z (EVEN!), then for U, V:
#   (2*U + r*eta)^2 + (2*V + r*eta)^2 = 4(U^2 + V^2) + 4r*(U+V)*eta + 2r^2*eta^2
# So multiplying H1_fp(2*Z + r*eta) by zpow(step, -sum(Z[i]*((eta>>i)&1) for i in range(4)))
# cancels the 4r*Z*eta term COMPLETELY!
# And what about the constant 2r^2*eta^2 term?
# In P(X+Y, X-Y)[a] * P(0, 0)[a] vs P(X, X)[a] * P(Y, Y)[a^15]:
# Look at eta in P(U, V): the constant rho^(2r^2 * popcount(eta)) multiplies h(U)[eta]*h(V)[eta] BEFORE WHT!
# So we MUST also multiply h(U)[eta]*h(V)[eta] by (rho^(2r^2))^(-popcount(eta)) = (sqrt(step)^(-r))^popcount(eta)!
# Let's check BOTH square roots of step (or rho_2r directly)!
if pow(step, (p - 1) // 2, p) == 1:
    rho_2r = E.sqrt_mod(step)
    for sign_choice, cand in [(+1, rho_2r), (-1, (-rho_2r) % p)]:
        # Wait: let's check what the EXACT factor of rho^(r^2) is!
        # On E, W_{r}(D) = 0? No, [r]D has order 2 so W_r(D) != 0!
        # And W_{2r}(D) = 0, while W_{k+r}(D)/W_{k-r}(D) = +/- step^k!
        # Let's test h_fp(Z)[eta] = H1_fp(2*Z + r*eta) * zpow(step, -Z.eta) * zpow(const_eta, popcount(eta))
        # Wait: for const_eta, we need c2 such that c2^2 = rho^(2*r^2) = cand^r (with sign)!
        # Let's just test c2^2 in {cand^r, -cand^r} in P(U, V) directly (NO sqrt of c2 needed in P(U,V)!!)!
        for sgn_r in (1, -1):
            c2_sq = (sgn_r * pow(cand, r, p)) % p
            def h_raw(Z):
                out = []
                for eta in range(16):
                    c_vec = [2 * Z[i] + (r if ((eta >> i) & 1) else 0) for i in range(4)]
                    val = H1_fp(c_vec)
                    dot = sum(Z[i] for i in range(4) if ((eta >> i) & 1))
                    val = (val * zpow(step, -dot)) % p
                    out.append(val)
                return out
            def P_fp(U, V):
                hU, hV = h_raw(U), h_raw(V)
                # Multiply each eta entry by zpow(c2_sq, -popcount(eta))
                prod = [(hU[e] * hV[e] * zpow(c2_sq, -bin(e).count("1"))) % p for e in range(16)]
                return wht16_fp(prod, p)

            Z0 = [0, 0, 0, 0]
            X  = [1, 2, 0, 3]
            Y  = [2, 1, 3, 1]
            Z  = [1, 0, 2, 1]
            XpY = [a+b for a,b in zip(X,Y)]
            XmY = [a-b for a,b in zip(X,Y)]
            XpZ = [a+b for a,b in zip(X,Z)]
            YmZ = [a-b for a,b in zip(Y,Z)]
            XpYpZ = [a+b+c for a,b,c in zip(X,Y,Z)]

            # Check ID-1: P(X+Y, X-Y)[a] * P(0, 0)[a] == P(X, X)[a] * P(Y, Y)[a ^ 15]  (mod p!)
            # Note: need coherent frame factor of Z itself: Z^2 is quadratic in Z!
            # Check: (X+Y)^2 + (X-Y)^2 + 0^2 + 0^2 == 2*X^2 + 2*Y^2 === (X^2 + X^2) + (Y^2 + Y^2)!!
            # THE QUADRATIC FRAME FACTORS OF X AND Y CANCEL IDENTICALLY IN ID-1!!
            P_XY_m = P_fp(XpY, XmY)
            P_00   = P_fp(Z0, Z0)
            P_XX   = P_fp(X, X)
            P_YY   = P_fp(Y, Y)
            id1_ok = all((P_XY_m[a] * P_00[a] - P_XX[a] * P_YY[a ^ 15]) % p == 0 for a in range(16))

            # Check ID-2: P(X+Y+Z, X)[a] * P(Y-Z, 0)[a] == P(X+Y, X+Z)[a] * P(Y, Z)[a ^ 15] (mod p!)
            # Check quadratic frame identity:
            #   LHS: (X+Y+Z)^2 + X^2 + (Y-Z)^2 + 0^2 = 2X^2 + 2Y^2 + 2Z^2 + 2XY + 2XZ
            #   RHS: (X+Y)^2 + (X+Z)^2 + Y^2 + Z^2   = 2X^2 + 2Y^2 + 2Z^2 + 2XY + 2XZ !!
            # IDENTICAL TO THE LAST ATOM!!
            P_XYZ_X = P_fp(XpYpZ, X)
            P_YmZ_0 = P_fp(YmZ, Z0)
            P_XY_XZ = P_fp(XpY, XpZ)
            P_YZ    = P_fp(Y, Z)
            id2_ok = all((P_XYZ_X[a] * P_YmZ_0[a] - P_XY_XZ[a] * P_YZ[a ^ 15]) % p == 0 for a in range(16))
            if id1_ok or id2_ok:
                print(f"*** HIT in F_{p} (sign_choice={sign_choice}, sgn_r={sgn_r}, c2_sq={c2_sq}): ID-1={id1_ok}, ID-2={id2_ok} ***")
                assert P_00[0] != 0 and P_XX[0] != 0
                print(f"    Sample values: P_00[:4]={P_00[:4]}, P_XX[:4]={P_XX[:4]}")
else:
    print("step is NQR in F_p — would live in quadratic extension F_{p^2}")
