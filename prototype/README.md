# Executable Python Prototype Suite (`prototype/`)

Zero-dependency pure Python 3 prototypes demonstrating Kiltz's $L[1/2, 2]$ discrete-log recovery pipeline, our `LHalf2Compact` / `LHalf2CompactV2` improvements, the pure $\mathbb{F}_p$ 1D plane-sum recovery, and the live 16-coordinate Level-2 WHT differential-addition ladder on the non-split 4D abelian variety $A_1 = E^4 / K_U$ over $\mathbb{F}_{211}$.

## Scripts

| Script | What it runs & verifies | Typical runtime |
|---|---|---:|
| `part1_kiltz_pipeline.py` | Full **black-box** Section 16/20/21 discrete-log recovery (Minkowski basis, 4D odd theta double sum, hyperplane probing, CRT lift, GCD extraction) on **16 real prime-order curves** ($\ell = 11$ to $257$, both $\ell \equiv 1, 3 \pmod 4$) | ~65s |
| `part2_lhalf2compact.py` | Empirical verification & benchmarks for **Theorems A, B, C1, C2** (exact $(B-1)^2/16$ rank, $12.2\times$ working-precision win on Chebyshev $[1/16, 1]$ vs. $[2, 2+1/64]$, quadratic binary box $\Phi(b)$, and **$275\times$ wall-clock FWHT speedup** at $r = 12$) | ~8s |
| `part3_finite_field_1d_net.py` | Pure finite-field ($\mathbb{F}_p$) Stange 2D elliptic net + **1D plane-sum recovery** $F_{1\mathrm{D}}(Z) = \sum_{j,k} (jk)\, x(Z + jP + kQ)$ recovering **100% of secrets** on 7 real prime-order curves (zero complex numbers, zero 4D abelian schemes) | ~2s |
| `part4_a1_level2_wht_identities.py` | Verifies the 16-coordinate Level-2 WHT differential-addition (ID-1) and 3-way triple-sum (ID-2) identities on $A_1 = E^4/K_U$ both over $\mathbb{C}$ (to $10^{-13}$) and **identically over $\mathbb{F}_{211}$** | ~3s |
| `part5_a1_level2_wht_ladder.py` | Runs a live **16-coordinate WHT differential-addition ladder** on the non-split 4D abelian variety $A_1 = E^4 / K_U$ over $\mathbb{F}_{211}$ for $k = 2, \dots, 10$ (using `wht_engine.py`), matching direct $H_1$ evaluation on all 16 coordinates with zero $b=256$ embedding and zero $m_0 \approx 10^{19}$ torsion grid | ~1s |
| `part6_v2_discoveries.py` | Empirically verifies **Theorems G, H, and K**: Eisenstein $A_2$ exact $(B-1)^2/36$ rank ($48\times$ Sturm tightening), parameter-free $c_{\mathrm{lat}} = 0$ 256-bit and NIST P-384 barriers, and the `wht_engine.py` block-recursive WHT + [`wht-power-saving-lean`](https://github.com/jacobalansussman/wht-power-saving-lean) ($z = 1 - 17{,}887{,}045/10^{10}$) doubling comparison | ~1s |
| `part7_secp256k1_cm_single_sum.py` | End-to-end pure-$\mathbb{F}_{277}$ verification of **Theorem L** on toy `secp256k1` ($y^2 = x^3 + 7$, $D = -3$ $\mathbb{Z}[\omega]$ CM): single 1D sum of length $\ell = 13$ on $E^2$ (zero 4D abelian varieties, zero Engine A) recovering the exact secret $x = 5$ via $-A / (2\bar{B}) \bmod \pi$ | <1s |
| `part8_game2_barriers.py` | Empirical verification of **Theorems P & Q (`LHalf2CompactV4`)**: exact parallelotope $(1+2L)^k$ recurrence, facets-only $k!$ destruction, scale-entropy & Heisenberg floors, hyperbolic $v\cdot w$ $d \ge 2$ orbit explosion, Pell cone quasi-isometry, and $L' \ge B^2/8$ indefinite aliasing threshold | <1s |
| `part9_continuous_orthant_ode.py` | Door 1 surprise twist: $2^{d-1}$-rank Plackett/Schläfli Pfaffian ODE computing the *continuous* complex Gaussian orthant integral $\Phi_d(\epsilon I - i\Omega)$ in $O(d^2 2^d \mathrm{poly}(P))$ time completely independent of $\epsilon$ (down to $\epsilon = 10^{-10}$, even for indefinite $\Omega$), proving the $(\log(1/\epsilon))^d$ barrier is 100% caused by the discrete lattice $\mathbb{Z}^d$ | ~1s |
| `wht_engine.py` | Shared WHT backend implementing both iterative radix-2 butterfly FWHT and recursive axis-splitting block WHT (mirroring `wht-power-saving-lean`), plus exact XOR-convolution doubling (`xor_conv_wht`) | library |

## Quick Start

```sh
cd prototype
python3 part9_continuous_orthant_ode.py
python3 part8_game2_barriers.py
python3 part7_secp256k1_cm_single_sum.py
python3 part6_v2_discoveries.py
python3 part5_a1_level2_wht_ladder.py
python3 part3_finite_field_1d_net.py
python3 part2_lhalf2compact.py
python3 part4_a1_level2_wht_identities.py
python3 part1_kiltz_pipeline.py
```

Requires only standard-library Python 3.9+ (no NumPy, SciPy, or external packages).
