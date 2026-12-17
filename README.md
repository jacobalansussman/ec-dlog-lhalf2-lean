# Lean 4 (`v4.30.0-rc2`) Formalization of $L[1/2, 2]$ ECDLP (`LHalf2`) & Compact-$o(1)$ Theory (`LHalf2Compact`)

A modular, zero-cheat Lean 4 repository containing **44 verified modules** across two components:

1. **`LHalf2/` (36 modules):** Formalization of Eike Kiltz's preprint *"Elliptic Curve Discrete Logarithms in $L[1/2, 2]$ Time"* ([`hexagon:2612.03048v1`](https://hexagonmath.org/pdf/2612.03048v1)), building on Kaiyi Zhang's specification ([`kzoacn/math`](https://github.com/kzoacn/math)) and our single-tape `TM0` Theorem 1.2 formalization ([`kzoacn/math#7`](https://github.com/kzoacn/math/pull/7)).
2. **`LHalf2Compact/` (8 modules) & Papers ([PDF](papers/compact_lhalf2_hexagon.pdf)):** Five new unconditional constant-tightening theorems for Kiltz's $o(1)$ overhead (collapsing Engine B at 256 bits from $2^{3918}$ to $2^{313}$ / $2^{169}$ and pulling the crossover vs. Pollard's rho down to NIST P-521) plus a formal 256-bit structural barrier proving `secp256k1` and NIST P-256 remain safe against this entire paradigm.

## Overview & Scope

All **44 Lean 4 modules** (`36` under `LHalf2/`, `8` under `LHalf2Compact/`, max module length 299 lines) compile cleanly with `-DwarningAsError=true`, **zero `sorry`**, **zero custom global `axiom`**, **zero `unsafe`**, **zero `implemented_by`**, and **zero `native_decide`**, and pass independent from-scratch kernel replay via `leanchecker --verbose --fresh` on both `LHalf2.Theorem11` and `LHalf2Compact.Main`.

### 1. Unconditional Theorems (`LHalf2/Theorem11.lean`)

Every computational, analytic, number-theoretic, elliptic-net, monic-algebra-trace, complex-theta, and single-tape `TM0` $L[1/2, 2]$ summation theorem is proved **100% unconditionally**:

- **Section 2 / Lemma 2.1 — Single-Tape `TM0` $L[1/2, 2]$ Exact Summation Engine** (`RateTwo`, `RadixBox`, `ShellExpansion`, `BoxPartition`, `SingleLevelLayout*`, `ExactSumBudgets*`, `ExactSumWidth*`, `ExactSumTM*`):
  - `lemma_2_1_rate_two`: proves unconditionally that `kiltzSumClock C_in` achieves `ECSolve.Specification.rate (kiltzSumClock C_in) 2` ($\lim_{q \to \infty} \log t(q) / \sqrt{\log q \log\log q} = 2$) and dominates the concrete single-tape `TM0` step count `totalBoxTM0Steps`.
  - `lemma_2_1_exact_sum_tm0`: concrete single-tape Mathlib `TM0` machine (reusing `Sqrt12.InnerMachine` + `TwoZoneTape` with $g$ uniform base-$B$ levels giving $Y^2$ frequencies instead of `Sqrt12`'s $Y^4$) computing the multi-box weighted quadratic-exponent sum $\sum_{\text{boxes}} \sum_w a(w) \prod_\lambda b_\lambda^{Q_\lambda(w)} \bmod p^e$ in $\le 2^{O(\sqrt{n})} Y^2 n^{d/2} = L[1/2, 2]$ single-tape steps and $2^{O(\sqrt{n})}$ peak working space.
- **Sections 16, 21, 23.1 — Isotropic Plane, Minkowski Lattice Basis, & Hyperplane/CRT/GCD Recovery** (`SumOfTwoSquares`, `IsotropicPlane`, `MinkowskiLattice*`, `HyperplaneRecovery*`):
  - `lemma_16_1_minkowski_basis`: unconditional proof via Mathlib's Minkowski convex-body theorem in $\mathbb{R}^4$ and Householder reflections that $\Lambda_X = \{z \in \mathbb{Z}^4 : z \bmod \ell \in V_X\}$ has an integer row basis $M \in \mathbb{Z}^{4 \times 4}$ satisfying $M^\top M = M M^\top = \ell I_4$ and $\ker(M \bmod \ell) = \mathrm{row}(M \bmod \ell) = V_X$.
  - `section_21_probe_recovers_x`: unconditional hyperplane detection on $\mathbb{F}_r^4$ ($r > 4$), row-matching-free CRT uniqueness for $F(Y, Z) = \prod_{i=1}^4 (Y - (m_i \cdot Z)^2)$, and $\gcd(X^\ell - X, \text{nonleading coeffs of } F(Y, u(X))) = X - x$.
- **Sections 6, 8, 9, 18.3, 23.2 — Algebraic Elimination & Elliptic-Net Root Cancellation** (`CommonDenomDouble`, `MonicTraceSelect`, `FourFactorNet`):
  - `prop_6_1_common_denom_doubling`: common-denominator doubling $P_{h,w} = D^{e_h} \cdot F_w$ with $3 e_h + 1 = 4^{h+1}$.
  - `lemma_8_1_monic_trace_select`: characteristic-free monic algebra trace selection over $\bigotimes_{i=1}^s R[t_i]/(f_i(t_i))$ (valid in characteristics 2 and 3, zero division by rank) plus companion-matrix trace degree bound (Prop. 9.1).
  - `lemma_23_1_four_factor_root_free`: four-factor elliptic-net cancellation eliminating all unknown $\ell$-th roots $\gamma_P, \gamma_Q, \gamma_{P+Q}$ via Bézout recovery of $\Gamma_B$ and $\beta_{B,\nu}$.
- **Section 20 — Complex-Analytic Fourfold Odd Theta Factorization** (`ThetaUniformization_P1`, `ThetaUniformization_P2a`, `ThetaUniformization_P2`):
  - `section_20_theta_factorization` & `section_20_theta_vanishes_on_lattice`: unconditional proof over $\mathbb{C}$ that summing the 4D odd theta product over $V_x = \langle u, v \rangle$ restricts Fourier indices to $V_x^\perp = V_x = \mathrm{row}(M)$ and factors identically into $\ell^2 \varepsilon_M \prod_{i=1}^4 \theta_{\text{odd}}(\ell(MZ)_i, \ell\tau)$, vanishing whenever $(MZ)_i \in \frac{1}{\ell}\mathbb{Z} + \tau\mathbb{Z}$.
- **Section 22 — Reduction to Prime Order** (`PrimeOrderReduce`, `AbelianInterface`):
  - `section_22_factored_order_correctPair`: unconditional Pohlig–Hellman + CRT order extraction and minimal discrete-log recovery matching `ECSolve.Specification.correctPair`.

### 2. End-to-End Theorem 1.1 & Corollary 1.2 (Explicit Algebraic-Geometry Interface)

- `theorem_1_1_prime_order_LHalf2 : FourfoldSumBridge deg → PrimeOrderAt 2 deg`
- `corollary_1_2_factored_order_LHalf2 : FourfoldSumBridge deg → FactoredOrderAt 2`

`LHalf2.AbelianInterface.FourfoldSumBridge` isolates the 4-dimensional abelian-scheme / genus-4 Siegel Sturm reduction bridge (Kiltz Sections 4–5, 7, 11, 17–19, 23.3–23.5 — which depend on abelian-scheme Riemann–Roch, projective normality of level-4 embeddings, faithfully flat descent along finite étale torsors, and genus-4 Siegel modular forms not yet in Mathlib `v4.30.0-rc2`) as an explicit, auditable Lean `structure` parameter rather than global axioms.

### 3. Compact $o(1)$ Theory & 256-Bit Structural Barrier (`LHalf2Compact/`, 8 Unconditional Modules)

In addition to formalizing `2612.03048v1`, `LHalf2Compact/` proves five new constant-tightening theorems and a sharp 256-bit lower-bound barrier unconditionally in Lean 4 (`leanchecker --verbose --fresh LHalf2Compact.Main`: exit 0, `13m55.2s`):

- **Theorem A (`GaussianSymmetry.lean`):** Exact level $2B$ orthogonal basis of $L_B$, order-4 Gaussian rotation invariance $a_j(Az) = a_j(z)$, orbit bound $\le (B+3)/4$, and exact $64/3 \approx 21.33\times$ Sturm tightening per level.
- **Theorem B (`UnrestrictedFourier.lean`):** Eliminates the box constraint on $j_i \in \mathbb{Z}$ (halving Appendix E's box dimension), tightens the cutoff to $R = \lfloor\sqrt{P}\rfloor + 2$, and proves Chebyshev extrapolation on $[1/16, 1]$ beats Kiltz's $[2, 2+1/64]$ Cauchy rate by $>20\times$ in degree.
- **Theorem C1 (`BinaryQuadBox.lean`):** Exact quadratic binary penalty $\Phi(b) = \sum b_i(b_i-1)$ ($\Phi(b)=0 \iff b \in \{0,1\}^m$, tail $< 2^{-P}$ for $\Lambda \ge P+m+4$), eliminating all $2^{746}$ short-box paths of Appendix E.
- **Theorem C2 (`FWHTDoubling.lean`):** Butterfly Fast Walsh–Hadamard Transform XOR-convolution diagonalization of Appendix F Eq. (F.2) doubling in $r \cdot 2^r$ operations instead of $4^r$.
- **Theorem D (`RateSqrtEight1D.lean`):** 1-dimensional simultaneous plane summation over $(j,k) \in [0,\ell)^2$ with shared $g$-level weight tables ($Y^2$ frequencies, zero 4D abelian schemes), achieving `ECSolve.Specification.rate ... (√8)`.
- **Theorem E (`Secp256k1Barrier.lean`):** Proves the idealized paradigm floor at 256 bits strictly exceeds $135 > 128$ for all $d \ge 1$ and $c_{\mathrm{lat}} \ge 1$ (`secp256k1` / NIST P-256 remain safe against this paradigm), while NIST P-521 ($n = 512$) crosses below Pollard's rho ($< 200 < 256$).

### Papers (`papers/`)
- **Abbreviated overview:** [`papers/compact_lhalf2_abbreviated.md`](papers/compact_lhalf2_abbreviated.md)
- **Full technical paper (Markdown):** [`papers/compact_lhalf2_full.md`](papers/compact_lhalf2_full.md)
- **Full technical paper (PDF):** [`papers/compact_lhalf2_hexagon.pdf`](papers/compact_lhalf2_hexagon.pdf)
- **Full paper (pdfLaTeX source for Hexagon submission):** [`papers/compact_lhalf2_hexagon.tex`](papers/compact_lhalf2_hexagon.tex)

## Verification Record

- **Toolchain:** Lean `v4.30.0-rc2`, pinned Mathlib (`5450b53e5ddc75d46418fabb605edbf36bd0beb6`), upstream `v1-objects` from `kzoacn/math`, and `sqrt12-objects` from `kzoacn/math#7`.
- **Compiler:** All 44 modules (`36` `LHalf2.*` + `8` `LHalf2Compact.*`) built with `-DwarningAsError=true` (0 errors, 0 warnings; no `.olean` binaries committed).
- **Hygiene audit:** 0 occurrences of `sorry`, custom global `axiom`, `unsafe`, `implemented_by`, or `native_decide`; 44/44 acyclic DAG.
- **Axiom audits (`LHalf2/Audit.lean` & `LHalf2Compact/Audit.lean`):**
  - All 12 top-level theorems in `LHalf2.Theorem11` depend strictly on `[propext, Classical.choice, Quot.sound]`.
  - All 6 top-level theorems in `LHalf2Compact.Main` depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Per-module kernel replay (`leanchecker --verbose`):** 36/36 `LHalf2.*` passed (`58.7s`, exit 0) and 8/8 `LHalf2Compact.*` passed (exit 0).
- **Full fresh kernel replays (`leanchecker --verbose --fresh`):**
  ```text
  replaying LHalf2.Theorem11 with --fresh      -> real 27m23.271s (exit 0)
  replaying LHalf2Compact.Main with --fresh    -> real 13m55.2s   (exit 0)
  ```

## Reproduction

Requires Lean `v4.30.0-rc2`, the pinned Mathlib packages from `kzoacn/math`, compiled `v1-objects`, and compiled `sqrt12-objects` (from [`kzoacn/math#7`](https://github.com/kzoacn/math/pull/7)):

```sh
./build_lhalf2.sh /path/to/.lake/packages /path/to/v1-objects /path/to/sqrt12-objects /path/to/lhalf2-objects 4
```
