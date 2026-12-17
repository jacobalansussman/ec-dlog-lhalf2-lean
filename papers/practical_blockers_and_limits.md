# Practical Blockers & Theoretical Limits of Classical Subexponential Prime-Field ECDLP

A concise technical audit synthesizing our post-Paper-1 research across `LHalf2CompactV2`–`V4` (Theorems F–Q), concrete bit-operation and RAM limits for deployed curves (`secp256k1`, NIST P-256, P-384, P-521), and our investigation of the two remaining theoretical doors past $L_p[1/2, 2]$.

---

## 1. Master Cost & Physical RAM Table (After All V1–V4 Optimizations)

Even after collapsing Engine A from $10^{1380} \to 1.2\times 10^{13}$ (`RiemannLevel2WHT`) $\to 26{,}112$ (`NoetherCuspBound`) $\to 0$ on `secp256k1` (`Secp256k1CMCollapse`), cutting weight tables $48\times$ per level (`EisensteinSymmetry`), slashing CRT by $-21.5$ bits (`PaleyBinomialCRT` + `CyclotomicTraceLowerBound`), and using Zolotarev extrapolation + FWHT/sub-log WHT (`SublogWHTDoubling`), deployed prime-field curves remain completely out of reach:

| Curve ($n$ bits) | Pollard's $\rho$ ($O(1)$ RAM) | CompactV2–V3 **Complex Toy** ($r=s$ / $r=2s$) | CompactV2–V3 **Actual $\mathbb{F}_p$ + CRT** ($r=s$ / $r=2s$) | **Peak Core FWHT RAM** ($\mathbb{F}_p$, $r=s$ / $r=2s$) |
|---|---:|---:|---:|---|
| **256** (`secp256k1`/P-256) | **$2^{128.0}$** | $2^{154.4}$–$2^{160.6}$ / $2^{183.4}$ | **$2^{226.8}$–$2^{248.5}$ / $2^{271.5}$–$2^{294.5}$** | $0.16\text{ EB}$ / **$2^{87}$–$2^{131}$ B** ($>10^3\times$ Earth's data) |
| **384** (NIST P-384) | **$2^{192.0}$** | $2^{195.7}$ / $2^{222.9}$ | **$2^{302.0}$ / $2^{357.7}$** | $220\text{ EB}$ / **$2^{108}$ B** |
| **521** (NIST P-521) | **$2^{260.5}$** | $2^{227.2}$ / $2^{258.8}$ | **$2^{325.0}$–$2^{350.1}$ / $2^{387.8}$–$2^{414.8}$** | $3\times 10^5\text{ EB}$ / **$2^{128}$–$2^{172}$ B** ($>$ atoms on Earth) |
| **1024** (1024-bit $\mathbb{F}_p$) | **$2^{512.0}$** | $2^{317.7}$ / $2^{360.6}$ | **$2^{465.0}$–$2^{487.5}$ / $2^{552.4}$–$2^{576.2}$** | $10^{15}\text{ EB}$ / **$2^{169}$–$2^{223}$ B** ($>$ atoms on Earth) |

- **Real $\mathbb{F}_p$ crossover vs. Pollard's $\rho$:** Complex toy sums cross near $400\text{–}528$ bits, **but** mandatory $\mathbb{F}_p$ CRT auxiliary primes push the actual crossover to **$n^* \approx 840\text{–}1{,}200$ bits** (destroying the NIST P-521 crossover).
- **Thermodynamic benchmark:** Even harnessing 100% of the Sun's energy in a 300 K Dyson sphere at the Landauer limit ($2^{181.5}$ ops/yr), running `CompactV2` ($\mathbb{F}_p$, $r = 2s$) on `secp256k1` takes $> 2^{90}\text{–}2^{113}$ years.

---

## 2. The Five Stacked Practical Blockers

1. **Mandatory $\mathbb{F}_p$ CRT Auxiliary Primes ($S_{\mathrm{CRT}} = \sum_{b \le X} (b-1) \propto n^2 Y^{4/g}$):**
   - Kills $g = 1$ (which would blow up to $Y^4$), forcing $g \ge 2$ ($s = 5d$, $r = 2s = 10d$).
   - **Proved unkillable:** Negative-definite real-exponential shifts blow up by $+85$ to $+1025$ bits for $d \ge 1$; our Galois lower bound (`CyclotomicTraceLowerBound.lean`) proves every integer lift needs $\ge \varphi(b-1)$ characters; native $p$-adic summation is blocked by $\gcd(p, p-1) = 1$ ($\widehat{\mathbb{Z}_p} = \mu_{p^\infty} \perp \mu_{p-1}$).
2. **Irreducible $2^{2s_0}$ Random-Access FWHT & Voronoi RAM Wall:**
   - Verified on real $y^2 = x^3 + 7$ over $\mathbb{F}_{2^{61}-1}$ and over $\mathbb{C}$: Kiltz's Theorem-of-the-Cube quadratic phase matrix $C$ is **100% full rank** across every cross-row block even before CRT (killing Hubbard–Stratonovich decoupling).
   - Unimodularity ($\det(F^\top G F) = 1$) forces 100% of all $2^{2s_0}$ parity cosets active at the unavoidable crossover depth (killing sparsity); checkpointed streaming to fit in 1 TB RAM explodes by $+2^{944}$ time at $n = 256$.
3. **Exact-Mod-$p$ $Y^2$ Frequency Wall ($\kappa = 2$):**
   - Over $\mathbb{C}$, Gaussian weights achieve $\kappa = 0$; over $\mathbb{F}_p$, even a $\pm 1$ rounding error becomes uniform random noise mod $p$. Exactness forces $\Omega(d B^2)$ per level (`RateLockInBarriers`, `KappaIndefiniteBarriers`).
4. **Engine A — Completely Crushed ($10^{1380} \to 26{,}112 \to 0$ on `secp256k1`):**
   - `RiemannLevel2WHT` drops $|U| \sim 10^{1380} \to 1.21 \times 10^{13}$; `NoetherCuspBound` replaces Siegel modular forms completely with $K_0 \le 26{,}112 h'$ ($\sim 512 h'$ via $U(2,2)$ for $\ell \equiv 1 \pmod 4$: `secp256k1`, P-256, P-521; note NIST P-384 has $\ell \equiv 3 \pmod 4$); `Secp256k1CMCollapse` eliminates Engine A entirely for $D = -3$ CM curves via a single length-$\ell$ sum on $E^2$.
5. **High-Precision Extrapolation ($K \cdot P \approx 2^{17}\text{–}2^{20}$):**
   - Even with optimal Zolotarev rational extrapolation ($1.891$ bits/node, $85\times$ better than Kiltz's Cauchy disk), 600–2,100 bits of working precision inflate RAM entries $10\times\text{–}33\times$ over `float64`.

---

## 3. Investigation of the Last Two Doors Past $L_p[1/2, 2]$

### Door 1: Non-Recursive Evaluation of the $d$-D Orthant Partial Theta Function $\Theta_+(\Omega, b, \epsilon)$ — **CLOSED**
- **Exact Siegel Integral & Hyperbolic Volume Obstruction:** Via Bringmann–Nazaroglu's modular completion, the sign sum $S_d(Z, b)$ equals a non-recursive $d$-dimensional integral of a full Siegel theta derivative over $\mathcal{M}_\epsilon = \{Z + i\,\mathrm{diag}(t_1, \dots, t_d) : t_j \in [\epsilon, 1]\} \subset \mathbb{H}_d$ (verified to $7.18 \times 10^{-15}$ in 1D and $1.4 \times 10^{-14}$ in 2D via exact $\mathrm{Sp}_4(\mathbb{Z})$ reduction). Because $\mathrm{Sp}_{2d}(\mathbb{Z})$ acts by **isometries** on $\mathbb{H}_d$, no one-shot $\gamma \in \mathrm{Sp}_{2d}(\mathbb{Z})$ can shrink $\mathrm{Vol}(\mathcal{M}_\epsilon) = (\log(1/\epsilon))^d$. Exact 2D SVD shows numerical rank growing linearly as $\sim 0.7 \log(1/\epsilon)$ with 23–49% off-diagonal energy.
- **Shintani/Mellin Natural Boundary:** $Z_+(\Omega, b; s)$ hits a natural boundary at $\mathrm{Re}(s) = d/4$ (fractal $\epsilon^{-d/4}$ scaling), blocking contour shifting.
- **Surprise Positive Contrast ([`prototype/part9_continuous_orthant_ode.py`](../prototype/part9_continuous_orthant_ode.py)):** The *continuous* complex Gaussian orthant integral $\Phi_d(\epsilon I - i\Omega) = \int_{\mathbb{R}_{\ge 0}^d} e^{-\pi x^\top (\epsilon I - i\Omega) x} dx$ **IS** computable in $O(d^2 2^d \mathrm{poly}(P))$ time — completely independent of $\epsilon$ — via a closed $2^{d-1}$-dimensional Plackett/Schläfli Pfaffian ODE (verified for $d = 2, 3, 4$ down to $\epsilon = 10^{-10}$, even for indefinite $\Omega$). The $(\log(1/\epsilon))^d$ barrier is 100% caused by the discrete lattice $\mathbb{Z}^d$ breaking scale invariance across $d$ scales simultaneously.

### Door 2: Exiting Quadratic Theta Sums Completely ($L[1/3]$ / Non-Theta Classical Routes) — **EVERY KNOWN BRIDGE BLOCKED**
As of December 17, 2026, only two classical subexponential prime-field ECDLP families exist:
1. **Family I (Oct–Nov 2026, Non-Theta BTN / ETH-Refutation):** Akshima–Bacho–Huang–Kiltz et al. ($2^{O(b/(\log b)^{1/4})}$), Kaarelson (Semaev via `#k-SAT`), Liu–Zhang–Ren (`ePrint 2026/3020`, $2^{O(b/\sqrt{\log\log b})}$) — all sit at **$L_p[1, o(1)]$** (exponentially slower than $L_p[1/2, 2]$, crossovers $> 2^{2^{17}}$).
2. **Family II (Dec 2026, Quadratic Theta / Elliptic Nets):** Zhang ($L_q[1/2, \sqrt{12}]$) and Kiltz ($L_q[1/2, 2]$).

Every known non-theta algebraic-geometry / analytic-number-theory bridge runs into a classical structural theorem:
- **Higher-degree $k \ge 3$ phases:** Theorem of the Cube ($\Delta^3 \mathcal{L} \cong \mathcal{O}$), Legendre transform non-closure ($k/(k-1) \in \mathbb{Z}_{\ge 2} \iff k = 2$), and rate blowup $\sqrt{k/2}$.
- **Number-field / Heegner lifting ($L[1/3]$ Xedni):** Quadratic Néron–Tate canonical height + Gross–Zagier cap points of norm $\le p$ over degree-$m$ fields at $\max_m \log_2 N \approx 65.3 \ll 256$ bits even on constant-conductor `secp256k1` ($y^2 = x^3 + 7$).
- **Higher-genus covers $C \to E$ over $\mathbb{F}_p$:** Enge–Gaudry ($\ge p^{4/3}$), GTTD ($\ge p^{4/3}$), and Diem plane models ($\ge p^1$) are all strictly worse than Pollard's $\rho$ ($p^{1/2}$).
- **Semaev over $\mathbb{F}_p$:** Lang–Weil eliminates intermediate algebraic factor bases; Coppersmith hits an unbridgeable $2^{m-1}\times$ exponent gap.
- **Alternative coherent sums:** Pairings blocked by embedding degree $k \approx p$; $p$-adic $\log_E$ / Coleman integration vanish identically on the unique Teichmüller $\ell$-torsion lift for $\ell \neq p$; Mumford's theta-group theory + Atiyah's (1957) classification of vector bundles on elliptic curves collapse even higher-rank bundles straight back to degree-2 theta functions.
- **OpenAI's Arithmetic Tensor Geometry (ATG, Dec 2026, `openai/math` families 382–385):** ATG is a *lower-bound / rigidity* framework (proving Schanuel, effective $abc$, Vojta, Bombieri–Lang, ERH, and Beal via wire-perimeter lower bounds under dual Euclidean + $2^q$-divisible errors) — it reinforces lifting/compression barriers rather than yielding faster attacks.

**Conclusion:** Breaking deployed prime-field ECC (`secp256k1`, P-256, P-384, P-521) classically would require either pushing `#k-SAT`/BTN contraction to $2^{O(\sqrt{n})}$ (simultaneously breaking AES/SHA-256) or inventing a new "linear-height smoothness lifting space" escaping Néron–Tate quadraticity. Fault-tolerant quantum computers (Shor's algorithm) remain the only realistic threat to deployed ECC.
