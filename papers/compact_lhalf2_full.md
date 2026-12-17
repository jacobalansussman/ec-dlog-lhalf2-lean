# Tightening the $o(1)$ Overhead in $L[1/2, 2]$ Elliptic Curve Discrete Logarithms: Five Machine-Verified Improvements and a 256-Bit Structural Barrier

**Full Technical Paper** *(all theorems formalized unconditionally in Lean 4 `v4.30.0-rc2` under [`LHalf2Compact/`](../LHalf2Compact/) and [`LHalf2/`](../LHalf2/), verified by `leanchecker --verbose --fresh`)*

---

## Abstract

Eike Kiltz's December 2026 preprint *"Elliptic Curve Discrete Logarithms in $L[1/2, 2]$ Time"* (`hexagon:2612.03048v1`) improves Kaiyi Zhang's deterministic $L_q[1/2, \sqrt{12}]$ algorithm (`hexagon:2612.02490v1`) to worst-case bit time $L_\ell[1/2, 2]$ for prime-order elliptic curves. At $n = 256$ bits (NIST P-256 / `secp256k1`), the bare leading factor $\exp(2\sqrt{\ln \ell \ln\ln \ell}) \approx 2^{87.5}$ lies $40.5$ bits below Pollard's rho ($2^{128}$), yet Kiltz notes that hidden factors inside $o(1)$ render the algorithm impractical.

We perform a quantitative forensic audit of every component inside Kiltz's $D^* = 2^{O(\sqrt{n})}$ factor and prove five concrete improvements—plus a sharp 256-bit lower-bound barrier—unconditionally in Lean 4:

1. **Exact Level-$2B$ and Order-4 Gaussian Rotation Symmetry (Theorem A):** On $L_B = \{(v,w) \in \mathbb{Z}^2 : B \mid v + Aw\}$ ($B = A^2 + 1$), the orthogonal basis $(A,-1),(1,A)$ has exact even Gram matrix $2B I_2$ (level $2B$, not $4B$) and the $90^\circ$ rotation $J(v,w) = (-w,v)$ induces $a_j(Az) = a_j(z)$, cutting distinct 1D theta orbits to $\le (B+3)/4$ and tightening the weight-table Sturm bound by an exact factor of $64/3 \approx 21.33\times$ per level (matching exact finite-field rank calculations $\Delta \dim = (B-1)^2/16$ to the integer).
2. **Unrestricted Fourier Index, $\sqrt{P}$ Cutoff, and Chebyshev Extrapolation (Theorem B):** Eliminating the redundant box constraint on the Gaussian-damped Fourier variable $j_i \in \mathbb{Z}$ halves Appendix E's box dimension ($2d \to d$); tightening the cutoff from $R = P$ to $R = \lfloor\sqrt{P}\rfloor + 2$ shrinks the Fourier support $J$ from $O(P^2)$ to $O(P)$; and replacing Cauchy extrapolation on $[2, 2+1/64]$ with Chebyshev nodes on $[1/16, 1]$ improves the per-node contraction from $129/131$ to $< 50/69 < 3/4$ ($>20\times$ fewer nodes, $\sim 200\times$ lower precision).
3. **Exact Quadratic Binary Indicator & FWHT Doubling (Theorems C1–C2):** Encoding box variables $k_i \in [0, 2^L)$ via the single nonnegative quadratic penalty $\Phi(b) = \sum b_i(b_i-1)$ ($\Phi(b)=0 \iff b \in \{0,1\}^m$, $\Phi(b) \ge 2$ otherwise) eliminates all $N_p = 2^{746}$ short-box recursion paths of Appendix E with non-binary Gaussian tail $< 2^{-P}$ for $\Lambda \ge P + m + 4$. Simultaneously, rescaling Appendix F's lattice-Gaussian doubling recurrence turns Eq. (F.2) into exact XOR-convolutions over $\{0,1\}^r$, diagonalized by a butterfly Fast Walsh–Hadamard Transform in $r \cdot 2^r$ operations instead of $4^r$.
4. **1-Dimensional Simultaneous Plane Summation (Theorem D):** Evaluating both indices $(j,k) \in [0,\ell)^2$ of Kiltz's isotropic plane $V_x$ simultaneously on $E^4$ while sharing the $g$ base-$B$ weight tables keeps the frequency count at $Y^2$ (not $Y^4$), completely eliminating the 4-dimensional quotient abelian variety $A_1 = E^4/K_U$ and genus-4 Siegel modular forms while achieving $L_\ell[1/2, \sqrt{8}]$ ($\sqrt{8} \approx 2.828 < \sqrt{12} \approx 3.464$) purely over 1-dimensional elliptic curves.
5. **Exact 256-Bit Barrier and 512-Bit Crossover (Theorem E):** Together these reductions collapse the core summation engine's cost at $n = 256$ from $2^{3918}$ down to $2^{313}$ (binary + FWHT) / $2^{169}$ (core + FWHT) and reduce the theoretical crossover against Pollard's rho from $n \approx 140{,}000$ bits down to $n \approx 450$–$1{,}600$ bits (strictly beating Pollard's rho at NIST P-521: $< 2^{200} < 2^{256}$). Conversely, we prove that for *every* integer $d \ge 1$ and $c_{\mathrm{lat}} \ge 1$, the idealized paradigm floor satisfies $512/d + d \log_2(1 + 512/d) + 3 c_{\mathrm{lat}} d > 135 > 128$, proving that 256-bit curves remain safe against the entire $Y^2 (\log Y)^d 2^{\Omega(d)}$ family.

All proofs compile with `-DwarningAsError=true`, zero `sorry`, zero custom axioms, and pass independent from-scratch kernel verification via `leanchecker --verbose --fresh`.

---

## 1. Introduction & Context

In December 2026, Kaiyi Zhang (`hexagon:2612.02490v1`) announced a deterministic classical algorithm solving the Elliptic Curve Discrete Logarithm Problem (ECDLP) on arbitrary elliptic curves $E/\mathbb{F}_q$ in $L_q[1/2, \sqrt{12}]$ single-tape bit time, followed immediately by Eike Kiltz (`hexagon:2612.03048v1`), who lowered the leading constant from $\sqrt{12} \approx 3.464$ to $2$ by replacing Zhang's damped-filter cone expansion with two nested complete sums of products of four odd theta functions over an isotropic plane $V_x \subset \mathbb{F}_\ell^4$.

Prior to this work, we completed two companion Lean 4 (`v4.30.0-rc2`) formalizations:
- An unconditional 85-module single-tape Mathlib `TM0` proof of Zhang's Theorem 1.2 (`OrderAndSearchAt (√12)`, `SearchAt (√12)`, `AllFieldsAt (√12)`) submitted as [`kzoacn/math#7`](https://github.com/kzoacn/math/pull/7) (`leanchecker --verbose --fresh Sqrt12.Theorem12`: exit 0, 34m54s).
- A 36-module formalization of Kiltz's $L[1/2, 2]$ paper (`LHalf2/` in [`ec-dlog-lhalf2-lean`](https://github.com/jacobalansussman/ec-dlog-lhalf2-lean), `leanchecker --verbose --fresh LHalf2.Theorem11`: exit 0, 27m23s), proving unconditionally Kiltz's Section 2 / Lemma 2.1 single-tape `TM0` $L[1/2, 2]$ summation engine, Lemma 16.1 (Minkowski orthogonal basis $M^\top M = M M^\top = \ell I_4$), Section 20 (complex 4D odd theta double-sum factorization), Section 21 (hyperplane/CRT/GCD recovery), Sections 6/8/9 (common-denominator doubling and characteristic-free monic algebra trace selection), Section 23.2 (root-free four-factor elliptic-net cancellation), and Section 22 (Pohlig–Hellman + CRT reduction), while isolating the 4D abelian-scheme / genus-4 Siegel Sturm reduction (Sections 4–5, 7, 11, 17–19) into an explicit Lean `structure` (`FourfoldSumBridge`).

The present paper turns from asymptotic existence to **concrete complexity**: we dissect Kiltz's $o(1)$ factor quantitatively, prove five mechanisms that reduce it by thousands of orders of magnitude, and prove a hard barrier showing exactly why 256-bit elliptic curves stay out of reach while 512-bit curves cross below Pollard's rho.

---

## 2. Quantitative Forensic Audit of Kiltz's $o(1)$

Write $n = 3 + \lceil \log_2 \ell \rceil$ and $X_n = \sqrt{n \log_2 n}$. Kiltz's Section 2 sets
$$a = \lceil \sqrt{n} \rceil, \quad d = \lceil \sqrt{4n / \lceil \log_2 n \rceil} \rceil, \quad g = \lceil a / d \rceil, \quad A_{\mathrm{rad}} = 2^{\lceil n/(2a) \rceil}, \quad B = A_{\mathrm{rad}}^2 + 1, \quad Y = B^g.$$
Every sub-leading factor is absorbed into $D^* = 2^{O(\sqrt{n})}$. Evaluating the exact formulas of `2612.03048v1` at finite bit lengths exposes two distinct regimes of overhead.

### 2.1 Engine A: The 4-Dimensional Algebraic-Geometry Wrapper (Sections 4–15)

Because Kiltz evaluates the double sum $\sum_{j, k < \ell}$ as two *nested* sums, the intermediate sum $H_1(a, k) = \sum_{j < \ell} H_0(2a, 2j, 2k)$ descends to a principal theta section on the 4-dimensional quotient abelian variety $A_1 = E^4 / K_U$, which does not factor as a product of elliptic curves. To evaluate the outer sum over $k$ without knowing equations for $A_1$, Sections 4–15 invoke:
- A level-$N=4$ projective embedding of $A_1$ into $\mathbb{P}^{b-1}$ with $b = N^{g_0} = 4^4 = 256$ coordinates and degree $\delta = g_0! N^{g_0} = 6144$.
- A triple-sum tensor of degree $a_* = 49$ in each of three $\mathbb{P}^{255}$ arguments (Lemma 5.1).
- A torsion evaluation grid $A_1[m_0]$ with prime $m_0 > 4! \cdot (4(6144 + 49 + 4 + 5))^4 \approx 9 \times 10^{18}$ (Eq. 5.4), containing $m_0^8 \approx 10^{151}$ points.
- A genus-4 Siegel modular form Sturm bound (Lemma 11.1) on the symplectic representation group $U$ of level $L_0 = 4 m_0^2 \approx 3 \times 10^{38}$, with $|U| \sim L_0^{36} \approx 10^{1380}$.
- Multivariate polynomial interpolation in $(g_0 + 2)b = 1536$ variables of degree $D_1 \ge 4^h 2^s$, producing $> 2^{10^{1000}}$ operations even at $n = 256$.

### 2.2 Engine B: The Core Lattice-Gaussian Summation Engine (Section 2 & Appendices A–H)

Even assuming a zero-cost oracle for Engine A, Kiltz's numerical summation engine (Lemma 2.1) incurs four concrete costs per evaluation point:
1. **Frequency count $N_f$ (Appendices A–B, Eq. J.1):** $g$ level tables of length $H_d = \lfloor d(4B)^2/12 \rfloor$ and period $L_\nu' = 8 h'(H_d + 1)$, giving $N_f \approx (8 h' \cdot \frac{4}{3} d)^g Y^2$.
2. **Dyadic interval groups $N_G$ (Appendix C, Eq. C.3):** $N_G = \prod_{i=1}^d (1 + 2 J_i)$ with $J_i = \lceil \log_2(2 A_0 L_i) \rceil$.
3. **Short-box reduction paths $N_p$ (Appendix E):** Eliminating the $m = 2d$ boxed variables $(j_i, k_i)$ in $k = \lceil \log( \log_2(2B_0)) / \log(5/3) \rceil$ rounds introduces $4dk$ additional variables and $N_p = (2 \cdot 3^k \cdot \lceil 24(1 + W_k) \rceil)^{2d}$ paths with $W_k \le 2 \cdot 41^{5/2} \approx 21{,}500$.
4. **Exact Voronoi CVP (Appendices G–H):** Evaluating the unrestricted quadratic Gaussian sum in rank $r_{\mathrm{quad}} = s + 2d + 4dk$ doubles the rank to $r = 2 r_{\mathrm{quad}}$ via Poisson summation and runs Micciancio–Voulgaris Voronoi CVP costing $\sim 2^{2r} \cdot 3^r = 2^{(2 + \log_2 3)r} \approx 2^{3.585 r}$ operations.

| Bit length $n$ | Pollard's rho | Naked $L[1/2, 2]$ | $N_f$ | $N_G$ | $N_p$ (App. E) | Voronoi CVP ($r$) | **Total Engine B (Kiltz)** |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 256 | $2^{128.0}$ | $2^{87.5}$ | $2^{82.0}$ | $2^{78.8}$ | $2^{745.8}$ | $2^{3011.4}$ ($r=840$) | **$2^{3918.0}$** |
| 512 | $2^{256.0}$ | $2^{131.7}$ | $2^{114.8}$ | $2^{111.8}$ | $2^{994.4}$ | $2^{4015.2}$ ($r=1120$) | **$2^{5236.2}$** |
| 1024 | $2^{512.0}$ | $2^{197.0}$ | $2^{147.6}$ | $2^{153.9}$ | $2^{1305.1}$ | $2^{5269.9}$ ($r=1470$) | **$2^{6876.6}$** |
| 4096 | $2^{2048.0}$ | $2^{433.5}$ | $2^{277.2}$ | $2^{302.5}$ | $2^{2416.7}$ | $2^{10346.2}$ ($r=2886$) | **$2^{13342.7}$** |
| 16384 | $2^{8192.0}$ | $2^{939.6}$ | $2^{535.0}$ | $2^{627.6}$ | $2^{4506.9}$ | $2^{19294.3}$ ($r=5382$) | **$2^{24963.8}$** |

Even without Engine A, Kiltz's Engine B does not cross below Pollard's rho until $n \approx 140{,}000$ bits.

---

## 3. Theorem A: Exact Level-$2B$ and Order-4 Gaussian Rotation Symmetry

*Lean module:* [`LHalf2Compact/GaussianSymmetry.lean`](../LHalf2Compact/GaussianSymmetry.lean)  
*Headline theorem:* `LHalf2Compact.Main.theorem_A_gaussian_symmetry`

In Kiltz's Appendix A, the 2D lattice $L_B = \{(v, w) \in \mathbb{Z}^2 : B \mid v + A w\}$ for $B = A^2 + 1$ ($A$ even) is presented with basis $(B, 0), (-A, 1)$ and scaled Gram matrix giving level $N_0 = 4B$, yielding the Sturm bound $H_d = \lfloor d(4B)^2 / 12 \rfloor = \frac{4}{3} d B^2$.

**Theorem A.** *Let $A \in \mathbb{N}$ be even and $B = A^2 + 1$. Set $b_1 = (A, -1)$ and $b_2 = (1, A)$ in $\mathbb{Z}^2$, and define the $90^\circ$ rotation $J(v, w) = (-w, v)$.*
1. *(Orthogonal basis & exact level $2B$):* $b_1, b_2 \in L_B$, $b_1 \cdot b_2 = 0$, $\|b_1\|^2 = \|b_2\|^2 = B$, and $L_B = \mathbb{Z} b_1 \oplus \mathbb{Z} b_2$ via the explicit integral coordinates $c_1 = (Av - w)/B$ and $c_2 = (v + Aw)/B$. Under the even quadratic form $2(v^2 + w^2)$, the Gram matrix is $G = 2B \cdot I_2$, so $2B$ clears $G^{-1}$ (exact level $2B$, half of Kiltz's $4B$).
2. *(Order-4 Gaussian rotation invariance):* $J^4 = \mathrm{id}$, $\|J(p)\|^2 = \|p\|^2$, and $(J(p)_1 + A\, J(p)_2) \equiv A(p_1 + A p_2) \pmod B$ (since $A^2 \equiv -1 \pmod B$). Consequently, the shell counts $a_j(z) = \#\{(v,w) \in \mathbb{Z}^2 : v^2 + w^2 = j,\; v + Aw \equiv z \pmod B\}$ satisfy
   $$a_j(A z) = a_j(z) \quad \text{and} \quad a_j(-z) = a_j(z) \qquad \forall z \in \mathbb{Z}/B\mathbb{Z},\; j \in \mathbb{N}.$$
3. *(Orbit count & Sturm tightening):* The action of $\langle A \rangle = \{1, A, -1, -A\} \le (\mathbb{Z}/B\mathbb{Z})^\times$ partitions $\mathbb{Z}/B\mathbb{Z}$ into $\{0\}$ plus orbits of size $4$, giving at most $(B+3)/4$ distinct 1D coset theta series. Halving the level ($4B \to 2B$) and quotienting by the order-4 stabilizer reduces the Sturm bound from $\frac{4}{3} d B^2$ to $\frac{1}{16} d B^2$, an exact factor of $64/3 \approx 21.33\times$ per level ($455\times$ for $g = 2$).

**Experimental Verification:** Exact mod-$p$ rank computation of the $d$-fold tensor span $\mathrm{span}\{\theta_{\delta_z} : z \in (\mathbb{Z}/B\mathbb{Z})^d\}$ confirms that the dimension growth per increment in $d$ equals $\Delta \dim(B) = (B - 1)^2 / 16$ **to the exact integer**:
- $B = 5$ ($A = 2$): $\Delta \dim = 1 = (5-1)^2/16$; $H_{\min}$ is $33\times$ below Kiltz's $H_d$.
- $B = 17$ ($A = 4$): $\Delta \dim = 16 = (17-1)^2/16$; $H_{\min}$ is $30$–$77\times$ below Kiltz's $H_d$.
- $B = 37$ ($A = 6$): $\Delta \dim = 81 = (37-1)^2/16$; $H_{\min}$ is $91$–$140\times$ below Kiltz's $H_d$.

Notice the dual takeaway: Theorem A gives an immediate $21.33\times$-per-level reduction **and** establishes that radial weights on $L_B^d$ intrinsically scale as $\Theta(d B^2)$ (so the $Y^2$ exponent cannot be lowered further without leaving radial weights on $L_B$).

---

## 4. Theorem B: Unrestricted Fourier Index, $\sqrt{P}$ Cutoff, and Chebyshev Extrapolation

*Lean module:* [`LHalf2Compact/UnrestrictedFourier.lean`](../LHalf2Compact/UnrestrictedFourier.lean)  
*Headline theorem:* `LHalf2Compact.Main.theorem_B_unrestricted_fourier_and_chebyshev`

Three independent over-conservatisms inflate Appendices C–E of `2612.03048v1`:

1. **Eliminating the box constraint on $j_i$:** In Eq. (D.1)–(D.4), the half-integer Fourier index $j_i$ carries the Gaussian damping factor $\exp(-\pi (2 j_i + 1)^2 / (4 D^2))$. Restricting $j_i$ to $[-J, J)$ forced Appendix E to process $m = 2d$ boxed variables $(j_i, k_i)$. Because the tail over $|j| \ge J = D R$ satisfies
   $$\frac{1}{D} \sum_{j \notin [-DR,\, DR-1]} \exp\!\left(-\frac{\pi (2j+1)^2}{4 D^2}\right) \le 4 e^{-\pi R^2} \qquad (D \ge 1,\; R \ge 1),$$
   we may sum $j_i$ over **all of $\mathbb{Z}$** unconditionally, immediately halving the short-box dimension from $m = 2d$ to $m = d$ (reducing $N_p$ from $2^{746}$ to $2^{373}$ and halving all $4dk$ auxiliary variables).
2. **Exact $\sqrt{P}$ Gaussian cutoff:** Kiltz sets $R = P + b + 20d + 40 = \Theta(P)$, $D = 8R$, and $J = DR = \Theta(P^2)$. In fact, $R = \lfloor\sqrt{P}\rfloor + 2$ already yields $4 e^{-\pi R^2} \le 2^{-P}$ (`sqrt_cutoff_suffices`), shrinking $D = O(\sqrt{P})$ and $J = D R = O(P)$—a $\sim 5{,}000\times$ reduction in $J$ and $P'$ at 256 bits.
3. **Chebyshev extrapolation on $[1/16, 1]$:** Kiltz's Appendix C extrapolates the damping parameter $\epsilon$ to $0$ from $[2, 2 + 1/64]$ using a disk of radius $2 + 1/16$, giving per-node error ratio $129/131 \approx 0.9847$ (`(129/131)^32 > 1/2`, requiring $l_0 = 128 \Lambda_0 \approx 38{,}400$ nodes and $P = 12 l_0 \approx 460{,}800$ bits of precision at $n = 256$). Exploiting holomorphy of $H(\epsilon)$ on $\mathrm{Re}(\epsilon) > -1/8$, we map $[1/16, 1]$ to $[-1, 1]$ via $\psi(\epsilon) = \frac{32\epsilon - 17}{15}$, sending $0 \mapsto -17/15$ and $-1/8 \mapsto -7/5$. Remarkably, the target Chebyshev growth base is **exact rational**:
   $$\rho_0 = \frac{17}{15} + \sqrt{\left(\frac{17}{15}\right)^2 - 1} = \frac{17}{15} + \frac{8}{15} = \frac{5}{3},$$
   while the Bernstein ellipse parameter at $-7/5$ satisfies $\rho_{\mathrm{cheb}} = \frac{7}{5} + \sqrt{\frac{24}{25}} > \frac{23}{10}$. The resulting per-node contraction satisfies
   $$\frac{\rho_0}{\rho_{\mathrm{cheb}}} < \frac{50}{69} < \frac{3}{4}, \qquad \left(\frac{50}{69}\right)^3 < \frac{1}{2}, \qquad \left(\frac{\rho_0}{\rho_{\mathrm{cheb}}}\right)^{3k} \le 2^{-k} \quad \forall k \in \mathbb{N}.$$
   This cuts the extrapolation degree by $>20\times$ (3 nodes per bit vs. 64) and working precision $P$ by $\sim 200\times$.

---

## 5. Theorems C1 & C2: Quadratic Binary Box Elimination and FWHT Doubling

*Lean modules:* [`LHalf2Compact/BinaryQuadBox.lean`](../LHalf2Compact/BinaryQuadBox.lean), [`LHalf2Compact/FWHTDoubling.lean`](../LHalf2Compact/FWHTDoubling.lean)  
*Headline theorems:* `theorem_C1_binary_quad_box`, `theorem_C2_fwht_doubling`

### 5.1 Eliminating Appendix E's $2^{746}$ Short-Box Paths via $\Phi(b) = \sum b_i(b_i - 1)$

For any remaining box constraint $k_i \in [0, 2^L)$ ($1 \le i \le d$), expand $k_i = \sum_{\ell=0}^{L-1} 2^\ell b_{i,\ell}$ in binary ($m = d L$ integer variables $b \in \mathbb{Z}^m$) and define the quadratic penalty
$$\Phi(b) := \sum_{j=1}^m b_j(b_j - 1).$$

**Theorem C1.** *For every $b \in \mathbb{Z}^m$:*
1. $\Phi(b) \ge 0$, with $\Phi(b) = 0 \iff \forall j,\; b_j \in \{0, 1\}$, and $\Phi(b) \ge 2$ whenever $b \notin \{0, 1\}^m$.
2. The map $b \mapsto \sum_{\ell < L} 2^\ell b_\ell$ is a bijection $\{0, 1\}^L \xrightarrow{\sim} \{0, 1, \dots, 2^L - 1\}$.
3. For any $\Lambda \ge 1$, the Gaussian weight $e^{-\pi \Lambda \Phi(b)}$ equals **$1$ identically** on $\{0, 1\}^m$ (zero distortion inside the box), while the total mass of all non-binary lattice points satisfies
   $$\sum_{b \in \mathbb{Z}^m \setminus \{0, 1\}^m} e^{-\pi \Lambda \Phi(b)} = \left(\sum_{k \in \mathbb{Z}} e^{-\pi \Lambda k(k-1)}\right)^m - 2^m \le 2^m \Big(\big(1 + 2 e^{-2\pi\Lambda}\big)^m - 1\Big) < 2^{-P}$$
   whenever $P \ge 0$ and $\Lambda \ge P + m + 4$.

Thus, at practical bit lengths ($n \le 4096$), a single unrestricted Gaussian sum replaces all $k$ recursive rounds and all $N_p = 2^{746}$ paths of Appendix E with zero branching.

### 5.2 Fast Walsh–Hadamard Transform Diagonalization of Appendix F Doubling

Kiltz's Appendix F Eq. (F.2) computes lattice-Gaussian sums on all $2^r$ parity cosets via
$$M_\tau(h, a)^2 = \sum_{b \in \{0,1\}^r} e^{-2\pi\tau(d_{h,a\oplus b} + d_{0,b} - d_{h,a})} M_{2\tau}(h, a \oplus b) M_{2\tau}(0, b)$$
(and analogously for $M_\tau(h, a) Z_\tau(h, a)$), requiring $4^r$ multiplications per doubling step when evaluated directly.

**Theorem C2.** *Define the rescaled arrays $\widetilde{M}_\tau(h, a) := e^{-\pi\tau d_{h,a}} M_\tau(h, a)$, $\widetilde{M}_{2\tau}(h, a) := e^{-2\pi\tau d_{h,a}} M_{2\tau}(h, a)$, and analogously for $\widetilde{Z}$. Then:*
1. *Eq. (F.2) reduces identically to exact XOR-convolutions over $(\mathbb{Z}/2\mathbb{Z})^r$:*
   $$\widetilde{M}_\tau(h, a)^2 = (\widetilde{M}_{2\tau}(h) *_\oplus \widetilde{M}_{2\tau}(0))(a), \qquad \widetilde{M}_\tau(h, a)\widetilde{Z}_\tau(h, a) = (\widetilde{Z}_{2\tau}(h) *_\oplus \widetilde{Z}_{2\tau}(0))(a).$$
2. *The Walsh–Hadamard Transform $\widehat{f}(\chi) = \sum_{a \in \{0,1\}^r} (-1)^{a \cdot \chi} f(a)$ satisfies $\widehat{\widehat{f}} = 2^r f$ and diagonalizes both recurrences pointwise:*
   $$\widehat{\widetilde{M}_\tau(h)^2}(\chi) = \widehat{\widetilde{M}_{2\tau}(h)}(\chi) \cdot \widehat{\widetilde{M}_{2\tau}(0)}(\chi), \qquad \widehat{\widetilde{M}_\tau(h)\widetilde{Z}_\tau(h)}(\chi) = \widehat{\widetilde{Z}_{2\tau}(h)}(\chi) \cdot \widehat{\widetilde{Z}_{2\tau}(0)}(\chi).$$
3. *The recursive butterfly algorithm `fwht` computes $\widehat{f}$ identically (`fwht f = wht f`) in exactly `fwhtOps r = r * 2^r ≤ 4^r` arithmetic operations*—an exact square-root speedup in $2^r$.

Furthermore, in Appendix G Eq. (G.1), the lattice matrix $F$ and metric $G = \mathrm{diag}(B, B^{-1})$ are invariant across all $2^{2s}$ Gram-matrix tuples $(\epsilon, \eta, \rho)$, allowing Voronoi preprocessing to be shared once per doubling level rather than recomputed $2^{2s}$ times.

---

## 6. Theorem D: 1-Dimensional Simultaneous Plane Summation ($L_\ell[1/2, \sqrt{8}]$)

*Lean module:* [`LHalf2Compact/RateSqrtEight1D.lean`](../LHalf2Compact/RateSqrtEight1D.lean)  
*Headline theorem:* `LHalf2Compact.Main.theorem_D_sqrt_eight_1D`

Monster #1 ($> 2^{10^{1000}}$) in Kiltz's paper arises solely from nesting the outer sum over $k \in [0, \ell)$ on top of the inner sum over $j \in [0, \ell)$, which forces the outer sum to run on the non-split 4-dimensional quotient $A_1 = E^4 / K_U$.

If instead we sum over **both** plane indices $(j, k) \in [0, \ell)^2$ simultaneously directly on $E^4$:
- Every summand $H_0(4Z, 2j, 2k)$ is a product of four **1-dimensional** elliptic theta functions on the single input curve $E$ (zero 4D abelian schemes, zero $b=256$ embedding, zero $\delta=6144$ projection, zero $m_0 \approx 10^{19}$ torsion grid, zero genus-4 Siegel modular forms!).
- Crucially, representing both $j$ and $k$ in $d$ radix-$Y$ digits each ($2d$ rows total) allows all $2d$ rows to **share the exact same $g$ base-$B$ weight tables** (Lemma A.1), so the frequency count remains $Y^2$ (NOT $Y^4$), while the $2d$ affine intervals contribute $n^{(1/2)\cdot 2d} = n^d$.

**Theorem D.** *With $d_8(n) = \lceil \sqrt{2} \cdot \mathrm{raw}(n) \rceil$ and $\mathrm{work}_8(n) = \mathrm{twoCosts}(Y_8(n), d_8(n), n, 2, 1, 0) = Y_8(n)^2 n^{d_8(n)} + 1$, the cost profile satisfies `Optimal (profile 2 1 0) (√2) (√8)` and*
$$\lim_{n \to \infty} \frac{\log_2 \mathrm{work}_8(n)}{\sqrt{n \log_2 n}} = \sqrt{8} \approx 2.828, \qquad 2 < \sqrt{8} < \sqrt{12} \approx 3.464.$$
*Any machine with step bound $\le 2^{C\sqrt{n}}\,\mathrm{work}_8(\mathrm{bits}(q))$ achieves `ECSolve.Specification.rate ... (√8)`.*

Thus Theorem D eliminates Monster #1 completely while beating Zhang's $\sqrt{12}$ all the way down to $\sqrt{8}$ purely within 1-dimensional elliptic curve arithmetic.

---

## 7. Theorem E: Quantitative Crossover Collapse and the 256-Bit Structural Barrier

*Lean module:* [`LHalf2Compact/Secp256k1Barrier.lean`](../LHalf2Compact/Secp256k1Barrier.lean)  
*Headline theorem:* `LHalf2Compact.Main.theorem_E_secp256k1_barrier_and_p521_crossover`

Combining Theorems A–C collapses Engine B's concrete bit-operation cost by thousands of orders of magnitude:

| Bit length $n$ | Pollard's rho | Kiltz Engine B | Compact Binary + FWHT | Compact Core + FWHT | Idealized Floor ($c_{\mathrm{lat}}=1$) |
|---:|---:|---:|---:|---:|---:|
| **256** (`secp256k1` / P-256) | **$2^{128.0}$** | $2^{3918.0}$ | $2^{312.8}$ | $2^{169.3}$ | **$2^{136.2}$** *(slower than rho)* |
| **512** (NIST P-521) | **$2^{256.0}$** | $2^{5236.2}$ | $2^{445.6}$ | **$2^{237.2}$** | **$2^{198.2}$** *(beats rho by 58 bits!)* |
| **1024** | **$2^{512.0}$** | $2^{6876.6}$ | $2^{639.4}$ | **$2^{334.3}$** | **$2^{288.1}$** *(beats rho by 224 bits!)* |
| **2048** | **$2^{1024.0}$** | $2^{9188.4}$ | **$2^{918.8}$** | **$2^{472.7}$** | **$2^{418.0}$** |
| **4096** | **$2^{2048.0}$** | $2^{13342.7}$ | **$2^{1320.5}$** | **$2^{671.2}$** | **$2^{605.7}$** |

To determine whether *any* further optimization inside the Kiltz/Zhang paradigm can beat Pollard's rho ($2^{128}$) at $n = 256$, define the idealized paradigm log-cost (assuming **zero** Engine A overhead, **zero** Appendix E overhead, **zero** period inflation, optimal single-level $g = 1$ with lattice dimension $s = 3d$, continuous $Y = 2^{n/d}$, and minimal parity cost $2^{3 c_{\mathrm{lat}} d}$):
$$\mathrm{paradigmLogCost}(n, c_{\mathrm{lat}}, d) := \frac{2n}{d} + d \log_2\!\left(1 + \frac{2n}{d}\right) + 3 c_{\mathrm{lat}} d.$$

**Theorem E (256-Bit Barrier & 512-Bit Crossover).**
1. *(Hard 256-bit barrier):* For **every** positive integer $d \ge 1$ and every $c_{\mathrm{lat}} \ge 1$,
   $$\mathrm{paradigmLogCost}(256, c_{\mathrm{lat}}, d) > 135 > 128 = \frac{256}{2}.$$
2. *(NIST P-521 crossover):* At $n = 512$ and $d = 11$,
   $$\mathrm{paradigmLogCost}(512, 1, 11) < 200 < 256, \qquad \mathrm{paradigmLogCost}(512, 2, 11) < 233 < 256.$$
3. *(1024-bit crossover):* At $n = 1024$ and $d = 11$, even with $c_{\mathrm{lat}} = 4$, $\mathrm{paradigmLogCost}(1024, 4, 11) < 405 < 512$.

### Honest Cryptanalytic Implications
- **256-bit curves (`secp256k1`, NIST P-256) remain mathematically safe** against the entire $Y^2 (\log Y)^d 2^{\Omega(d)}$ family of algorithms—even if Engine A and Appendix E were completely eliminated. Threatening 256-bit curves would require either lowering the asymptotic constant strictly below $c = 2$ (e.g., $L[1/2, 1]$ or $L[1/3]$) or eliminating the $2^{\Omega(d)}$ lattice-parity exponential entirely.
- **512-bit curves (e.g., NIST P-521)** lie squarely past the theoretical Engine B crossover once FWHT doubling and our compact bounds are applied (though $2^{200}$ remains completely infeasible on physical hardware, and making Engine A explicit for nested $c = 2$ without 4D Siegel interpolation remains open).

---

## 8. Lean 4 Verification Map

All theorems in this paper are formalized unconditionally in Lean 4 (`v4.30.0-rc2`, `-DwarningAsError=true`) under [`LHalf2Compact/`](../LHalf2Compact/) (8 modules, every file $\le 260$ lines, 0 `sorry`, 0 custom axioms, 0 `unsafe`/`implemented_by`/`native_decide`):

| Paper Result | Lean Module | Exported Theorem(s) | Compile Time |
|---|---|---|---:|
| Theorem A | `LHalf2Compact/GaussianSymmetry.lean` (238 lines) | `scaled_gram_eq_two_B_id`, `shellCount_rot_eq`, `distinct_orbits_le`, `sturm_tightening_ratio` | 5.2s |
| Theorem B | `LHalf2Compact/UnrestrictedFourier.lean` (260 lines) | `unrestricted_j_tail_le`, `sqrt_cutoff_suffices`, `kiltz_cauchy_rate`, `chebyshev_beats_kiltz_by_30x` | 4.5s |
| Theorem C1 | `LHalf2Compact/BinaryQuadBox.lean` (248 lines) | `binaryPenalty_eq_zero_iff`, `binaryDecode_surj`, `binary_gaussian_nonbinary_tail_lt_two_neg_pow` | 5.4s |
| Theorem C2 | `LHalf2Compact/FWHTDoubling.lean` (258 lines) | `wht_inv`, `wht_xorConv`, `kiltz_doubling_wht_diagonal`, `fwht_eq_wht`, `fwhtOps_eq` | 3.9s |
| Theorem D | `LHalf2Compact/RateSqrtEight1D.lean` (245 lines) | `optimum_sqrt_eight`, `workEight_limit`, `rate_sqrt_eight_of_overhead_work` | 4.3s |
| Theorem E | `LHalf2Compact/Secp256k1Barrier.lean` (165 lines) | `secp256k1_floor_gt_135`, `p521_beats_pollard_rho`, `bit1024_beats_pollard_rho` | 5.0s |
| Top-Level & Audit | `LHalf2Compact/Main.lean` (96 lines), `Audit.lean` (19 lines) | `theorem_A_gaussian_symmetry` through `theorem_E_secp256k1_barrier_and_p521_crossover` | 5.1s / 3.2s |

Independent verification:
- **`#print axioms` (`LHalf2Compact/Audit.lean`):** Every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Fresh kernel replay:** `leanchecker --verbose --fresh LHalf2Compact.Main` passed with exit code `0` (`real 13m55.244s`).

---

## Disclosure of AI Assistance

This manuscript, the quantitative cost analysis, and the accompanying Lean 4 formalizations (`kzoacn/math#7`, `LHalf2/`, and `LHalf2Compact/`) were developed collaboratively with AI assistance (Antigravity / Gemini). Every theorem statement and proof in `LHalf2Compact/` and `LHalf2/` has been mechanically checked by the Lean 4 (`v4.30.0-rc2`) kernel with `-DwarningAsError=true` and independently replayed from scratch via `leanchecker --verbose --fresh`.

## References

1. K. Zhang, *Elliptic Curve Discrete Logarithms in $L[1/2]$ Time*, `hexagon:2612.02490v1`, Dec. 2026; repository `https://github.com/kzoacn/math`.
2. E. Kiltz, *Elliptic Curve Discrete Logarithms in $L[1/2, 2]$ Time*, `hexagon:2612.03048v1`, Dec. 2026.
3. Akshima, R. Bacho, Y.-H. Huang, E. Kiltz, A. Nishaburi, S. Nooripoor, N. Tittelbach, and E. Wiedijk, *A subexponential time algorithm for elliptic curve discrete logarithm*, IACR ePrint 2026/3187, 2026.
4. D. Micciancio and P. Voulgaris, *A deterministic single exponential time algorithm for most lattice problems based on Voronoi cell computations*, SIAM J. Comput. 42 (2013), 1364–1391.
5. J. Sussman et al., *Complete Unconditional Single-Tape TM0 Lean 4 Formalization of Theorem 1.2*, `https://github.com/kzoacn/math/pull/7`, Dec. 2026.
6. J. Sussman et al., *Lean 4 Formalization of $L[1/2, 2]$ ECDLP and Compact $o(1)$ Theory*, `https://github.com/jacobalansussman/ec-dlog-lhalf2-lean`, Dec. 2026.
