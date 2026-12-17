# Shrinking the Hidden Constants in $L[1/2, 2]$ Elliptic Curve Discrete Logarithms — and Why 256-Bit Curves Stay Safe

**Abbreviated Overview** *(companion to the full technical paper and machine-verified Lean 4 proofs in [`ec-dlog-lhalf2-lean`](https://github.com/jacobalansussman/ec-dlog-lhalf2-lean))*

---

## 1. The Puzzle: $2^{87.5}$ vs. $2^{3918}$

In December 2026, two remarkable preprints broke the classical exponential barrier for the Elliptic Curve Discrete Logarithm Problem (ECDLP) on arbitrary elliptic curves over finite fields $\mathbb{F}_q$:

- **Kaiyi Zhang** (`hexagon:2612.02490v1`) gave a deterministic single-tape algorithm in $L_q[1/2, \sqrt{12}]$ time (which we fully formalized on single-tape Mathlib `TM0` in [`kzoacn/math#7`](https://github.com/kzoacn/math/pull/7)).
- **Eike Kiltz** (`hexagon:2612.03048v1`) sharpened the leading constant from $\sqrt{12} \approx 3.464$ down to **$2$**, achieving $L_\ell[1/2, 2]$ bit time.

At 256 bits—the size of Bitcoin's `secp256k1` and NIST P-256—the **leading term alone** of Kiltz's bound is
$$\exp\!\big(2\sqrt{\ln(2^{256})\,\ln\ln(2^{256})}\big) \approx 2^{87.5},$$
which looks **40 bits faster** than Pollard's rho ($2^{128}$). Yet Kiltz explicitly warns that large hidden constants inside the "$o(1)$" term make the attack completely impractical.

This paper asks two concrete questions:
1. **Exactly how big is Kiltz's "$o(1)$", and how far can new mathematical ideas shrink it?**
2. **Can any improvement within this $L[1/2, 2]$ framework actually break 256-bit curves?**

Every theorem below has been **formally proved in Lean 4** (`v4.30.0-rc2`, zero `sorry`, zero custom axioms, independently replayed from scratch by `leanchecker --verbose --fresh`).

---

## 2. Where the Astronomical Overhead Actually Lives

Opening up Kiltz's "$o(1)$" factor $D^* = 2^{O(\sqrt{n})}$ at $n = 256$ reveals two completely different layers of overhead:

1. **The Algebraic-Geometry Wrapper (Sections 4–15, "Monster #1"):** Because Kiltz evaluates two *nested* sums on $E^4$, the intermediate sum lives on a 4-dimensional quotient abelian variety $A_1 = E^4 / K_U$ that does not split into elliptic curves. Treating $A_1$ as a black box forces a level-4 projective embedding into $\mathbb{P}^{255}$ ($b = 256$ coordinates), a projection of degree $\delta = 6144$, a torsion grid prime $m_0 \approx 10^{19}$ ($10^{151}$ grid points), and genus-4 Siegel modular form Sturm bounds ($|U| \sim 10^{1380}$)—pushing total cost past **$2^{10^{1000}}$**.
2. **The Core Numerical Summation Engine (Section 2 & Appendices A–H, "Engine B"):** Even if you had a magical zero-cost oracle for the algebraic-geometry wrapper, Kiltz's core lattice-Gaussian engine *by itself* costs roughly **$2^{3918}$** operations at $n = 256$, and does not beat Pollard's rho until **$n \approx 140{,}000$ bits**:
   - Appendix A/B weight tables & period inflation: $\sim 2^{18}$ extra bits;
   - Appendix E recursive short-box reduction: $N_p \approx \mathbf{2^{746}}$ paths and $336$ extra lattice dimensions;
   - Appendix G/H exact Voronoi CVP in rank $r \approx 840$: $\approx \mathbf{2^{3011}}$ operations.

---

## 3. Five Lean-Verified Improvements That Collapse the Overhead

We introduce five concrete, unconditionally machine-verified mathematical improvements (`LHalf2Compact/`):

1. **Exact Level-$2B$ & 4-Fold Gaussian Rotation Symmetry (`GaussianSymmetry.lean` — 21.3× smaller tables per level):**  
   The 2D digit-representation lattice $L_B = \{(v, w) : B \mid v + Aw\}$ ($B = A^2 + 1$) has orthogonal basis $(A, -1), (1, A)$ of squared norm $B$, so its true modular level is $2B$ (not $4B$). Moreover, $90^\circ$ rotation $(v, w) \mapsto (-w, v)$ preserves norms and multiplies residues by $A \pmod B$, cutting distinct 1D theta orbits to $\le (B + 3)/4$ and tightening the weight-table Sturm bound from $\frac{4}{3} d B^2$ to $\frac{1}{16} d B^2$—an exact **$64/3 \approx 21.3\times$** reduction per level ($455\times$ at two levels), matching exact numerical rank measurements to the integer.

2. **Unrestricted Fourier Variable, $\sqrt{P}$ Cutoff, & Chebyshev Extrapolation (`UnrestrictedFourier.lean`):**  
   In Kiltz's interval-smoothing Fourier sum, the index $j_i$ already decays like a Gaussian $e^{-\pi r_{j_i}^2/(4D^2)}$. Dropping its redundant box constraint immediately cuts Appendix E's dimension in half ($2d \to d$). Fixing the over-conservative cutoff $R = P$ to the true Gaussian scale $R = \lfloor\sqrt{P}\rfloor + 2$ shrinks the Fourier range $J$ from $O(P^2)$ to $O(P)$ ($\sim 5{,}000\times$ smaller at 256 bits). Finally, replacing Kiltz's Cauchy extrapolation on $[2, 2 + 1/64]$ (rate $129/131 \approx 0.985$) with Chebyshev nodes on $[1/16, 1]$ improves the per-node rate to $< 50/69 < 3/4$, cutting extrapolation degree by $> 20\times$ and working precision by $\sim 200\times$.

3. **Exact Quadratic Binary Penalty — Killing Appendix E's $2^{746}$ Paths (`BinaryQuadBox.lean`):**  
   Every integer box $k_i \in [0, 2^L)$ is encoded in binary via $k_i = \sum_{\ell < L} 2^\ell b_{i,\ell}$ with the single nonnegative quadratic penalty $\Phi(b) = \sum b_{i,\ell}(b_{i,\ell} - 1)$. Because $\Phi(b) = 0$ *if and only if* every $b_{i,\ell} \in \{0, 1\}$ and $\Phi(b) \ge 2$ everywhere else, one Gaussian weight $e^{-\pi \Lambda \Phi(b)}$ reproduces the exact box with non-binary tail $< 2^{-P}$ for $\Lambda \ge P + m + 4$—eliminating all $N_p = 2^{746}$ short-box paths in a single sum.

4. **Fast Walsh–Hadamard Transform Doubling (`FWHTDoubling.lean` — $O(r 2^r)$ vs. $O(4^r)$):**  
   After rescaling by $e^{-\pi \tau d_{h,a}}$, Kiltz's Appendix F lattice-Gaussian doubling recurrence becomes an exact XOR-convolution over $\{0, 1\}^r$. Our verified butterfly Walsh–Hadamard Transform diagonalizes it pointwise, cutting every doubling step from $4^r$ operations down to $r \cdot 2^r$ (an exact square-root speedup in $2^r$).

5. **1-Dimensional Simultaneous Plane Summation (`RateSqrtEight1D.lean` — Eliminating 4D Abelian Schemes):**  
   Summing over both plane indices $(j, k) \in [0, \ell)^2$ *simultaneously* on $E^4$—sharing the same $g$ base-$B$ weight tables so the frequency count remains $Y^2$ rather than $Y^4$—eliminates the 4-dimensional quotient $A_1 = E^4/K_U$ and genus-4 Siegel modular forms completely. Everything runs purely on the 1-dimensional elliptic curve $E$, improving Zhang's $\sqrt{12} \approx 3.464$ down to **$\sqrt{8} \approx 2.828$** without Monster #1.

---

## 4. The Honest Cryptanalytic Verdict: 512 Bits Crosses Over, 256 Bits Stays Safe

Combining these improvements collapses Engine B's cost at $n = 256$ from **$2^{3918}$** down to **$2^{313}$** (exact binary + FWHT) / **$2^{169}$** (core + FWHT), and lowers the theoretical crossover against Pollard's rho from **$n \approx 140{,}000$ bits** to **$n \approx 450$–$1{,}600$ bits**—formally beating Pollard's rho at **NIST P-521** ($2^{200} < 2^{256}$) and **1024 bits** ($2^{405} < 2^{512}$).

**Why 256-bit curves (`secp256k1`, NIST P-256) remain mathematically safe:**  
We also prove a hard structural lower bound (`Secp256k1Barrier.lean`). Even if one magically eliminated *all* algebraic-geometry overhead, *all* Appendix E overhead, and *all* table-period inflation, any algorithm in the $Y^2 \cdot (1 + 2\log_2 Y)^d \cdot 2^{3 c_{\mathrm{lat}} d}$ paradigm with minimal parity cost $c_{\mathrm{lat}} \ge 1$ satisfies
$$2 \cdot \frac{256}{d} + d \log_2\!\left(1 + \frac{512}{d}\right) + 3 c_{\mathrm{lat}} d > 135 > 128 \qquad \text{for every integer } d \ge 1.$$

In short: our improvements slash the hidden overhead by more than **$2^{3600}\times$**, bringing the theoretical crossover down into the 512-bit range—while proving that threatening real-world 256-bit elliptic-curve cryptography will require a fundamentally new algorithmic paradigm (either breaking the constant below $c = 2$ or eliminating the $2^{\Omega(d)}$ lattice-parity exponential altogether).

---

## 5. Machine Verification Summary

All six theorems are unconditionally proved in Lean 4 (`v4.30.0-rc2`, `-DwarningAsError=true`) under [`LHalf2Compact/`](../LHalf2Compact/), depend strictly on Lean's three standard axioms (`[propext, Classical.choice, Quot.sound]`), and pass full independent from-scratch kernel replay:

```text
$ leanchecker --verbose --fresh LHalf2Compact.Main
replaying LHalf2Compact.Main with --fresh
real 13m55.244s (exit 0)
```
