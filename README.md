# Lean 4 (`v4.30.0-rc2`) Formalization of $L[1/2, 2]$ ECDLP (`LHalf2`), Compact-$o(1)$ Theory (`V1`–`V4`), ATG ECC Defense (`ATGDefense`), & Python Prototypes

A modular, zero-cheat Lean 4 repository containing **67 verified modules** across six components plus a zero-dependency executable Python prototype suite:

1. **`LHalf2/` (36 modules):** Formalization of Eike Kiltz's preprint *"Elliptic Curve Discrete Logarithms in $L[1/2, 2]$ Time"* ([`hexagon:2612.03048v1`](https://hexagonmath.org/pdf/2612.03048v1)), building on Kaiyi Zhang's specification ([`kzoacn/math`](https://github.com/kzoacn/math)) and our single-tape `TM0` Theorem 1.2 formalization ([`kzoacn/math#7`](https://github.com/kzoacn/math/pull/7)).
2. **`LHalf2Compact/` (8 modules) & Papers ([PDF](papers/compact_lhalf2_hexagon.pdf)):** Five unconditional constant-tightening theorems for Kiltz's $o(1)$ overhead (Theorems A–E) plus a 256-bit structural barrier.
3. **`LHalf2CompactV2/` (8 modules):** Follow-up breakthroughs (Theorems F–K): $10^{1367}\times$ Level-2 WHT collapse of Monster #1 at $c = 2$, Eisenstein $A_2$ ($48\times$), parameter-free ($c_{\mathrm{lat}} = 0$) 256-bit & NIST P-384 barriers, unconditional $c = 2$ lock-in barriers, pure-$\mathbb{F}_p$ 1D plane recovery, and sub-log WHT doubling ([`wht-power-saving-lean`](https://github.com/jacobalansussman/wht-power-saving-lean), $z = 1 - 17{,}887{,}045/10^{10}$).
4. **`LHalf2CompactV3/` (6 modules):** Four new unconditional theorems (Theorems L–O): unconditional 0-bridge $L[1/2, 2]$ single-sum $E^2$ collapse for `secp256k1`-family ($D = -3$ $\mathbb{Z}[\omega]$ CM) curves, zero-Siegel-modular-form Noether Normalization cusp bound ($1.21\times 10^{13} \to 26{,}112$), Paley-balanced signed binomial + Eisenstein $48^2\times$ CRT speedup, and exact Galois $\varphi(b-1)$ lower bound + $p$-adic Teichmüller obstruction.
5. **`LHalf2CompactV4/` (4 modules):** Game 2 structural barriers closing both recursive multidimensional Weyl-sum renormalization ($\alpha < 1/2$) and indefinite/harmonic weight constructions ($\kappa < 2$) (Theorems P–Q).
6. **`ATGDefense/` (5 modules):** Formal cryptographic defense theorems (Theorems R–T) deriving ECC hardness barriers from OpenAI's December 2026 Arithmetic Tensor Geometry (`openai/math`, families 382 & 383 — parameterized as explicit, zero-global-axiom Lean hypotheses): `ClassicalABC` $\implies$ exact Szpiro bound & polylogarithmic Xedni/$L[1/3]$ lifting wall; dual-error wire-perimeter lower bounds for EC addition & Semaev summation tensors; and period irrationality-exponent-2 resilience against Liouville CF jumps & multi-period alignment.
7. **`prototype/` (10 Python 3 scripts, zero external dependencies):** Live black-box Section 16/20/21 discrete-log recovery on 16 real curves, empirical verification of Theorems A–Q, pure $\mathbb{F}_p$ 1D plane recovery, shared recursive block-WHT engine (`wht_engine.py`), live 16-coord 4D $A_1$ WHT ladder mod 211, live $\mathbb{F}_{277}$ single-sum `secp256k1` ($y^2 = x^3 + 7$) CM recovery, and the Door 1 continuous complex orthant Pfaffian ODE demo.

## Overview & Scope

All **67 Lean 4 modules** (`36` `LHalf2/`, `8` `LHalf2Compact/`, `8` `LHalf2CompactV2/`, `6` `LHalf2CompactV3/`, `4` `LHalf2CompactV4/`, `5` `ATGDefense/`, max module length 299 lines) compile cleanly with `-DwarningAsError=true`, **zero `sorry`**, **zero custom global `axiom`**, **zero `unsafe`**, **zero `implemented_by`**, and **zero `native_decide`**, and pass independent from-scratch kernel replay via `leanchecker --verbose --fresh` on all six entrypoints (`LHalf2.Theorem11`, `LHalf2Compact.Main`, `LHalf2CompactV2.Main`, `LHalf2CompactV3.Main`, `LHalf2CompactV4.Main`, `ATGDefense.Main`).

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

### 4. Compact $o(1)$ Theory v2: Level-2 WHT Collapse, Parameter-Free Barriers & Sub-Log WHT (`LHalf2CompactV2/`, 8 Unconditional Modules)

- **Theorem F (`RiemannLevel2WHT.lean`):** Exact 16-coordinate Level-2 WHT differential-addition (ID-1) and 3-way triple-sum (ID-2) identities on $A_1 = E^4 / K_U$, 8-nullwerte even symmetry, and the explicit order-4 unitary $U(2,2)$ automorphism $J$ preserving `LHalf2.planeV` for $\ell \equiv 1 \pmod 4$ (replaces Kiltz Sections 4–5: $b = 256 \to 16$, $m_0 \approx 10^{19} \to E[2]^4$, Siegel index $10^{1380} \to 10^{13}$).
- **Theorem G (`EisensteinSymmetry.lean`):** Order-6 Eisenstein $A_2$ lattice ($B = A^2 + A + 1$, $Q(v,w) = v^2 + vw + w^2$) with orbit count $(B+5)/6$ and exact **$48\times$** per-level Sturm tightening over Kiltz (**$2.25\times$** over Theorem A).
- **Theorem H (`ParameterFreeBarrier.lean`):** Parameter-free **$c_{\mathrm{lat}} = 0$** 256-bit barrier (`128 < zeroLatLogCost 256 d` for all $d \ge 1$), NIST P-384 FWHT security barriers (`> 192` even with Theorem A's $d/16$ discount, and `> 220` for rank-$2s$), and the integral lattice determinant lower bound ($B \le N_0 \wedge B^{2m} \le N_0^k \implies 2m \le k$).
- **Theorem I (`RateLockInBarriers.lean`):** Unconditional $c = 2$ lock-in barriers: 1D covering-radius lower bound $H \ge d (B/2)^2$, quotient-remainder floor $\rho \ge 1/2$ with positive telescoping slope $\log_2 3 / \log_2(1/\rho) > 1$, AM–GM rate minimum $2\sqrt{\kappa\alpha}$ + $k$-D weight-index cancellation, and the $\det(G) = \ell^2$ single-sum splitting no-go theorem.
- **Theorem J (`DirectPlaneFp.lean`):** Exact pure-$\mathbb{F}_p$ 1D plane-sum discrete-jump recovery identity $C(1) - C(0) = \ell(\ell-1)/2 - \ell y$ and base-$B$ separability of $j \cdot k$.
- **Theorem K (`SublogWHTDoubling.lean`):** Connects Kiltz Appendix F doubling directly to [`jacobalansussman/wht-power-saving-lean`](https://github.com/jacobalansussman/wht-power-saving-lean) ($z = 1 - 17{,}887{,}045/10^{10}$), proving `sublogDoublingCost C r = o(r * 2^r)` while preserving the $2^r$ lower bound.

### 5. Compact $o(1)$ Theory v3: `secp256k1` Single-Sum Collapse, Zero-Siegel Noether Bound & CRT Optimality (`LHalf2CompactV3/`, 6 Unconditional Modules)

- **Theorem L (`Secp256k1CMCollapse.lean`):** Formalizes $\mathbb{Z}[\omega]$, the $2 \times 2$ Hermitian matrix $M^\dagger M = \ell I_2$ on $E^2$, the $\mu_6$-invariant pair $(A, B)$ with $A^2 + 4 N(B) = \ell^2$, zero-ambiguity discrete-log recovery $x = -A / (2\bar{B}) \bmod \pi$ (invariant under both $\mu_6$ scaling and row swap), and direct connection to `LHalf2.ExactSumTM.kiltzSumClock` achieving `ECSolve.Specification.rate ... 2` with **zero 4D abelian schemes** and **zero `FourfoldSumBridge`**.
- **Theorem M (`NoetherCuspBound.lean`):** Elementary zero-Siegel-modular-form Noether Normalization order bound `Φ.order ≤ w * degX * h'` directly on `PowerSeries K`, weight-$\le 2$ leading-monomial bound, exact $g = 4$ factor **$26{,}112$** ($> 4.6 \times 10^8\times$ smaller than $[\mathrm{Sp}_8(\mathbb{Z}) : \Gamma_4(2,4)]$), exact $U(2,2)$ index **$737{,}280$** ($> 1.64 \times 10^7\times$ smaller), and exact SEC2/NIST curve-order mod-12 classifications (`secp256k1`, `P-256`, `P-384`, `P-521`).
- **Theorem N (`PaleyBinomialCRT.lean`):** Zero-shift signed binomial identity $a(xy) = \binom{x + ay}{2} - \binom{x}{2} - \binom{ay}{2}$ with $\binom{n}{2} \ge 0$ on all $\mathbb{Z}$, exact Paley-balanced off-diagonal exponent identity + spectral upper bound, and the $48^2 = 2304\times$ ($> 2^{11}$) Eisenstein $A_2$ quadratic CRT bonus.
- **Theorem O (`CyclotomicTraceLowerBound.lean`):** Free $2\times$ even-character vanishing on standard CRT lifts, exact Galois $\varphi(b-1)$ character-support lower bound + unit-support optimality, and the $\gcd(p, p-1) = 1$ $p$-adic Teichmüller continuity obstruction.

### 6. Game 2 Barriers Beyond $c = 2$ (`LHalf2CompactV4/`, 4 Unconditional Modules)

- **Theorem P (`AlphaWeylBarriers.lean`):** Proves the exact parallelotope facet-peeling recurrence $T_{\mathrm{full}}(k, L) = (1 + 2L)^k$, facets-only $k!$ destruction $2^k k! \binom{L}{k} \le T_{\mathrm{fac}}(k, L)$, fixed-order peeling equivalence $T_{\mathrm{peel}}(L, k, L) = (1 + 2L)^k$, universal scale-entropy conservation $M^{d \log_M (\log_2 Y)} = (\log_2 Y)^d$, and the Heisenberg giant-step floor $e \le c / \ln c$.
- **Theorem Q (`KappaIndefiniteBarriers.lean`):** Proves the non-split Pell cone quasi-isometry $v^2 \le u_0^2(v^2 - D w^2)$, the indefinite phase + positive-damping $8L < (B-1)^2$ aliasing barrier ($\exp(-\varepsilon(v^2+w^2)) < \exp(-\varepsilon(2L))$ for all $\varepsilon > 0$), the generalized arbitrary-weight covering bound $d(B/2)^2 \le H$ for any $w : (\mathrm{Fin}\,d \to \mathbb{Z}) \to \mathbb{C}$, $\kappa\text{-}\alpha$ positivity conservation ($2\sqrt{1\cdot 1} = 2$), and multi-D hyperbolic orbit explosion.

### 7. Arithmetic Tensor Geometry (ATG) ECC Defense Theorems (`ATGDefense/`, 5 Modules, Zero Global Axioms)

Parameterizes OpenAI's December 2026 `openai/math` ATG theorems (families 382 & 383) as explicit, zero-axiom Lean `structure` hypotheses — cleanly separated from our unconditional `LHalf2Compact`–`V4` proofs:

- **Theorem R (`ABCToSzpiroAndXedni.lean`):** Proves OpenAI's `ClassicalABC` (`EffectiveABCHyp`, family 383) implies the exact Szpiro discriminant inequality $\Delta_0^{1-5\varepsilon} < C\,\mathrm{rad}(\Delta_0)^{6(1+\varepsilon)}$ (exponent $\to 6^+$) on minimal Weierstrass curves, plus the Mordell–Weil height-ellipsoid bound $(2\lfloor\sqrt{T/\lambda_1}\rfloor+1)^r$ placing degree-10 `secp256k1` lifts $>210$ bits short of $2^{256}$ (closing Xedni / $L[1/3]$ lifting).
- **Theorem S (`WirePerimeterECCDefense.lean`):** Formalizes OpenAI's 2D wire-perimeter geometry (equilateral triangle $= 3/2$, square $= 2$, regular $k$-gon $= k\sin(\pi/k)$) and proves that under `ATGWireLowerBoundHyp` (family 382, allowing simultaneous relative Euclidean error + $2^q$-divisible arithmetic error), 3-register EC addition $(P,Q,P+Q)$ requires wire capacity $\ge (\frac{3}{2}-\delta)n$ ($> \frac{5}{4}n > n$), 4-register $E^4$ couplings require $\ge (2-\delta)n$, and $k$-register Semaev summation couplings require $\ge (k\sin(\pi/k)-\delta)n$.
- **Theorem T (`PeriodIrrationalityDefense.lean`):** Proves OpenAI's period irrationality exponent 2 (`IrrationalityExpTwo`, family 382) rules out Liouville giant-step continued-fraction jumps on elliptic periods ($q_{k+1} < c^{-1} q_k^{1+\varepsilon}$, exact tower bound $q_k \le (M q_0)^{\beta^k}$), and `SimultaneousPeriodDiophantine` forces an exponential-in-$d$ denominator wall $q \ge (c/\delta)^{d/2}$ for simultaneous $d$-period alignment.

### Executable Python Prototype Suite (`prototype/`)
- See [`prototype/README.md`](prototype/README.md) for runnable zero-dependency Python 3 scripts (`part1`–`part9` + `wht_engine.py`).

### Papers (`papers/`)
- **Paper 1 — Abbreviated overview:** [`papers/compact_lhalf2_abbreviated.md`](papers/compact_lhalf2_abbreviated.md)
- **Paper 1 — Full technical paper (Markdown):** [`papers/compact_lhalf2_full.md`](papers/compact_lhalf2_full.md)
- **Paper 1 — Full technical paper (PDF):** [`papers/compact_lhalf2_hexagon.pdf`](papers/compact_lhalf2_hexagon.pdf)
- **Paper 1 — pdfLaTeX source (Hexagon):** [`papers/compact_lhalf2_hexagon.tex`](papers/compact_lhalf2_hexagon.tex)
- **Paper 2 — Self-Contained Paper (Engine A Collapse, Unified CM, Zero-Bridge Recovery, Genus-2 RM, Parameter-Free Security, Factoring & $c=2$ Barriers, & ATG Defense — PDF):** [`papers/paper2_ecdlp_barriers_hexagon.pdf`](papers/paper2_ecdlp_barriers_hexagon.pdf)
- **Paper 2 — pdfLaTeX source (Hexagon):** [`papers/paper2_ecdlp_barriers_hexagon.tex`](papers/paper2_ecdlp_barriers_hexagon.tex)
- **Companion Lean `v4.37.0` Palomar repository (`CMCollapse`, `BridgeClosure`, `Genus2HCDLP`, `FactoringBarriers`):** [`jacobalansussman/ec-dlog-palomar`](https://github.com/jacobalansussman/ec-dlog-palomar)
- **Continuous complex Gaussian orthant Pfaffian ODE Python package:** [`jacobalansussman/complex-orthant-ode`](https://github.com/jacobalansussman/complex-orthant-ode)
- **Practical blockers & theoretical limits (Doors 1 & 2 notes):** [`papers/practical_blockers_and_limits.md`](papers/practical_blockers_and_limits.md)

## Verification Record

- **Toolchain:** Lean `v4.30.0-rc2`, pinned Mathlib (`5450b53e5ddc75d46418fabb605edbf36bd0beb6`), upstream `v1-objects` from `kzoacn/math`, and `sqrt12-objects` from `kzoacn/math#7`.
- **Compiler:** All 67 modules (`36` `LHalf2.*` + `8` `LHalf2Compact.*` + `8` `LHalf2CompactV2.*` + `6` `LHalf2CompactV3.*` + `4` `LHalf2CompactV4.*` + `5` `ATGDefense.*`) built with `-DwarningAsError=true` (0 errors, 0 warnings; no `.olean` binaries committed).
- **Hygiene audit:** 0 occurrences of `sorry`, custom global `axiom`, `unsafe`, `implemented_by`, or `native_decide`; 67/67 acyclic DAG.
- **Axiom audits (`*/Audit.lean` across all 6 components):**
  - All 12 top-level theorems in `LHalf2.Theorem11` depend strictly on `[propext, Classical.choice, Quot.sound]`.
  - All 6 top-level theorems in `LHalf2Compact.Main` depend strictly on `[propext, Classical.choice, Quot.sound]`.
  - All 9 audited theorems in `LHalf2CompactV2.Main` & `RateLockInBarriers` depend strictly on `[propext, Classical.choice, Quot.sound]`.
  - All 6 audited theorems in `LHalf2CompactV3.Main`, `NoetherCuspBound`, & `CyclotomicTraceLowerBound` depend strictly on `[propext, Classical.choice, Quot.sound]`.
  - All 6 audited theorems in `LHalf2CompactV4.Main`, `AlphaWeylBarriers`, & `KappaIndefiniteBarriers` depend strictly on `[propext, Classical.choice, Quot.sound]`.
  - All 6 audited theorems in `ATGDefense.Main`, `ABCToSzpiroAndXedni`, & `PeriodIrrationalityDefense` depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Per-module kernel replay (`leanchecker --verbose`):** 36/36 `LHalf2.*`, 8/8 `LHalf2Compact.*`, 7/7 `LHalf2CompactV2.*`, 5/5 `LHalf2CompactV3.*`, 3/3 `LHalf2CompactV4.*`, and 4/4 `ATGDefense.*` passed (exit 0).
- **Full fresh kernel replays (`leanchecker --verbose --fresh`):**
  ```text
  replaying LHalf2.Theorem11 with --fresh        -> real 27m23.271s (exit 0)
  replaying LHalf2Compact.Main with --fresh      -> real 13m55.2s   (exit 0)
  replaying LHalf2CompactV2.Main with --fresh    -> real 10m36.836s (exit 0)
  replaying LHalf2CompactV3.Main with --fresh    -> real 26m57.569s (exit 0)
  replaying LHalf2CompactV4.Main with --fresh    -> real 10m6.221s (exit 0)
  replaying ATGDefense.Main with --fresh         -> real 8m21.121s (exit 0)
  ```

## Reproduction

Requires Lean `v4.30.0-rc2`, the pinned Mathlib packages from `kzoacn/math`, compiled `v1-objects`, and compiled `sqrt12-objects` (from [`kzoacn/math#7`](https://github.com/kzoacn/math/pull/7)):

```sh
./build_lhalf2.sh /path/to/.lake/packages /path/to/v1-objects /path/to/sqrt12-objects /path/to/lhalf2-objects 4
```
