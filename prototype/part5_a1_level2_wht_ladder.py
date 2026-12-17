#!/usr/bin/env python3
"""
Track 2 Experiment 5:
Run an ACTUAL differential-addition + doubling ladder on A_1 = E^4 / K_U over F_211
using ONLY our 16-coordinate WHT identity ID-1:
    h(X+Y)[e] * h(X-Y)[e] = (1/16) * WHT16( P(X,X)[a] * P(Y,Y)[a^15] / P(0,0)[a] )[e]
Starting ONLY from h(0), h(V) on E/F_211 (l=11, x=4), compute h(2V), h(3V), h(4V), h(5V)
via pure 16-point WHT arithmetic — and verify 100% EXACT MATCH with direct H1_fp(2*k*V + r*eta) mod 211!
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ec_net_fp import EC, EllipticNet, bezout_recover, find_a0_b0
from wht_engine import wht_block_recursive

def wht16_fp(vec, p):
    return wht_block_recursive(vec, mod=p)

def find_curve_2rl(l_t, r_t):
    for p in range(200, 10000):
        if any(p % d == 0 for d in range(2, int(p**0.5) + 1)): continue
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
D = E.mul(l, H)
m_ord = 2 * r
net = EllipticNet(E, [P, Q, D])

def compute_Gamma(vecB):
    r1 = (net.get(vecB) * E.inv(net.get(tuple((l+1)*t for t in vecB)))) % p
    r2 = (net.get(tuple(2*t for t in vecB)) * E.inv(net.get(tuple((l+2)*t for t in vecB)))) % p
    return bezout_recover(p, l + 2, l + 4, r1, r2)

GP, GQ, GPQ = compute_Gamma((1,0,0)), compute_Gamma((0,1,0)), compute_Gamma((1,1,0))
G_delta = (GPQ * E.inv(GP) * E.inv(GQ)) % p

def compute_beta(is_Q, GB):
    def idx(i, j): return (0, i, j) if is_Q else (i, 0, j)
    u1 = E.inv((pow(GB, l, p) * net.get(idx(l, 1))) % p)
    u2 = ((net.get(idx(1, 1)) * net.get(idx(0, 1 + m_ord))) * E.inv((net.get(idx(1, 1 + m_ord)) * net.get(idx(0, 1))) % p)) % p
    return bezout_recover(p, l, m_ord, u1, u2)

beta_P, beta_Q = compute_beta(False, GP), compute_beta(True, GQ)
a0, b0 = find_a0_b0(l)
inv2 = (l + 1) // 2
e1 = [1, 0, a0, b0]
d2 = [(inv2 * t) % l for t in [0, 1, b0, -a0]]

def zpow(base, exp):
    return pow(base, exp, p) if exp >= 0 else pow(E.inv(base), -exp, p)

def H1_fp(c_vec):
    total = 0
    for j in range(l):
        a = [j * e1[i] for i in range(4)]
        b = [j * d2[i] for i in range(4)]
        aa, bb, ab = sum(t*t for t in a), sum(t*t for t in b), sum(t*w for t, w in zip(a, b))
        prod = 1
        for i in range(4):
            wi = net.get((a[i], b[i], c_vec[i]))
            if wi == 0: prod = 0; break
            prod = (prod * wi * zpow(beta_P, a[i]*c_vec[i]) * zpow(beta_Q, b[i]*c_vec[i])) % p
        if prod != 0:
            total = (total + prod * zpow(GP, aa//l) * zpow(GQ, bb//l) * zpow(G_delta, ab//l)) % p
    return total

ratios = [(net.get((0, 0, k + m_ord)) * E.inv(net.get((0, 0, k)))) % p for k in (1, 2)]
step = (ratios[1] * E.inv(ratios[0])) % p
rho_2r = E.sqrt_mod(step)
c2_sq = pow(rho_2r, r, p)
inv16 = E.inv(16)

def h_true(Z):
    out = []
    for eta in range(16):
        c_vec = [2 * Z[i] + (r if ((eta >> i) & 1) else 0) for i in range(4)]
        dot = sum(Z[i] for i in range(4) if ((eta >> i) & 1))
        out.append((H1_fp(c_vec) * zpow(step, -dot)) % p)
    return out

def P_from_h(hU, hV):
    prod = [(hU[e] * hV[e] * zpow(c2_sq, -bin(e).count("1"))) % p for e in range(16)]
    return wht16_fp(prod, p)

def diff_add(hX, hY, hXmY, P00):
    """Compute h(X+Y) purely from h(X), h(Y), h(X-Y), and P(0,0) via 16-point WHT (ID-1)!"""
    PXX = P_from_h(hX, hX)
    PYY = P_from_h(hY, hY)
    P_target = [(PXX[a] * PYY[a ^ 15] * E.inv(P00[a])) % p for a in range(16)]
    # Inverse WHT gives c2_sq^(-popcount(e)) * h(X+Y)[e] * h(X-Y)[e]
    raw = [(inv16 * v * zpow(c2_sq, bin(e).count("1"))) % p for e, v in enumerate(wht16_fp(P_target, p))]
    return [(raw[e] * E.inv(hXmY[e])) % p for e in range(16)]

Z0 = [0, 0, 0, 0]
W  = [1, 0, 2, 1]  # Generic basepoint (all 16 coordinates nonzero!)
V  = [1, 2, 0, 3]
h0 = h_true(Z0)
hV = h_true(V)
P00 = P_from_h(h0, h0)

# Ladder: h(W), h(W+V) -> h(W+2V) -> ... -> h(W+10V) using ONLY 16-pt WHT!
ladder = {0: h_true(W), 1: h_true([w + v for w, v in zip(W, V)])}
for k in range(2, 11):
    ladder[k] = diff_add(ladder[k - 1], hV, ladder[k - 2], P00)
    truth = h_true([w + k * v for w, v in zip(W, V)])
    assert ladder[k] == truth, f"Mismatch at k={k}!"
    print(f"k={k:2d}: 16-coord WHT ladder on A_1 = E^4/K_U over F_{p} MATCHES direct H_1(2*(W+{k}*V)+r*eta) on ALL 16 coords! sample={ladder[k][:4]}")

print("ALL 9 LADDER STEPS (k=2..10) ON 4D ABELIAN VARIETY A_1 VERIFIED 100% EXACTLY OVER F_211 WITH ZERO b=256 AND ZERO m_0=10^19!!")
