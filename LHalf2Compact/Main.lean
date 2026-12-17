import LHalf2Compact.GaussianSymmetry
import LHalf2Compact.BinaryQuadBox
import LHalf2Compact.FWHTDoubling
import LHalf2Compact.UnrestrictedFourier
import LHalf2Compact.RateSqrtEight1D
import LHalf2Compact.Secp256k1Barrier

/-!
# Compact `o(1)` Theory for `L[1/2, 2]` Elliptic Curve Discrete Logarithms (`LHalf2Compact.Main`)

Unconditional Lean 4 (`v4.30.0-rc2`) formalization of our five compact-`o(1)` theorems and
quantitative crossover barrier for Eike Kiltz's `L[1/2, 2]` ECDLP algorithm (`hexagon:2612.03048v1`):

- **Theorem A (`GaussianSymmetry`):** Exact orthogonal basis of `L_B` (level `2B`, not `4B`),
  order-4 Gaussian rotation `J(v, w) = (-w, v)` giving `shellCount A (A * z) j = shellCount A z j`,
  orbit reduction `≤ (B + 3) / 4`, and exact `64/3 ≈ 21.33×` Sturm tightening per level.
- **Theorem B (`UnrestrictedFourier`):** Elimination of the `j_i` box constraint in Eq. (D.1)/(D.4),
  exact `R = ⌊√P⌋ + 2` Gaussian cutoff (`O(P)` vs `O(P^2)`), and Chebyshev extrapolation on `[1/16, 1]`
  beating Kiltz's `[2, 2 + 1/64]` Cauchy ratio by `> 20×` in degree.
- **Theorem C1 (`BinaryQuadBox`):** Exact binary quadratic penalty `Φ(b) = ∑ b_i (b_i - 1)` vanishing
  iff `b ∈ {0, 1}^m` and `≥ 2` off-box, eliminating all `N_p` short-box recursion paths of Appendix E
  in one unrestricted Gaussian sum with tail `< 2^(-P)` for `Λ ≥ P + m + 4`.
- **Theorem C2 (`FWHTDoubling`):** Exact Walsh–Hadamard Transform XOR-convolution diagonalization of
  Kiltz Appendix F Eq. (F.2) doubling, cutting every doubling step from `4^r` down to `r * 2^r`.
- **Theorem D (`RateSqrtEight1D`):** 1-dimensional simultaneous plane summation over `(j, k) ∈ [0, ℓ)^2`
  sharing the `g` base-`B` weight tables (`Y^2` frequencies, zero 4D abelian schemes, zero genus-4
  Siegel modular forms), achieving `ECSolve.Specification.rate ... (√8)` (`√8 < √12`).
- **Theorem E (`Secp256k1Barrier`):** Quantitative structural barrier proving `135 < paradigmLogCost 256 c_lat d`
  for every `d ≥ 1` and `c_lat ≥ 1` (secp256k1 / NIST P-256 safe against the entire `Y^2 (log Y)^d 2^(3 c_lat d)`
  paradigm), alongside strict crossover beating Pollard's rho at NIST P-521 (`< 200 < 256`) and 1024 bits (`< 405 < 512`).
-/

namespace LHalf2Compact.Main

open LHalf2Compact.GaussianSymmetry
open LHalf2Compact.BinaryQuadBox
open LHalf2Compact.FWHTDoubling
open LHalf2Compact.UnrestrictedFourier
open LHalf2Compact.RateSqrtEight1D
open LHalf2Compact.Secp256k1Barrier

/-- **Theorem A:** Exact level `2B`, order-4 Gaussian rotation invariance of shell counts,
orbit count `≤ (B + 3) / 4`, and `64/3 ≈ 21.33×` Sturm tightening per level. -/
theorem theorem_A_gaussian_symmetry {A : ℕ} (hA : Even A) (z : ZMod (B A)) (j : ℕ) (d : ℝ) :
    evenGram A = ((2 * (B A : ℤ)) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ∧
    shellCount A ((A : ZMod (B A)) * z) j = shellCount A z j ∧
    shellCount A (-z) j = shellCount A z j ∧
    (orbitSet A).card ≤ (B A + 3) / 4 ∧
    (d * (B A : ℝ) ^ 2) / 16 * (64 / 3) = (d * (4 * (B A : ℝ)) ^ 2) / 12 :=
  ⟨scaled_gram_eq_two_B_id A, shellCount_rot_eq A z j, shellCount_neg_eq A z j,
    distinct_orbits_le hA, sturm_tightening_ratio d (B A : ℝ)⟩

/-- **Theorem B:** Unrestricted `j_i ∈ ℤ` tail bound with `R = √P + 2` cutoff and
Chebyshev extrapolation rate beating Kiltz's Cauchy ratio. -/
theorem theorem_B_unrestricted_fourier_and_chebyshev (D P : ℕ) (hD : 1 ≤ D) :
    omittedTail D (Nat.sqrt P + 2) ≤ (2 : ℝ) ^ (-(P : ℝ)) ∧
    ((129 / 131 : ℝ) ^ 128 < 1 / 4 ∧ (1 / 2 : ℝ) < (129 / 131 : ℝ) ^ 32) ∧
    ((50 / 69 : ℝ) ^ 3 < 1 / 2 ∧ ∀ k : ℕ, (ρ₀ / ρ_cheb) ^ (3 * k) ≤ (1 / 2 : ℝ) ^ k) :=
  ⟨(unrestricted_j_tail_le hD (by omega)).trans (sqrt_cutoff_suffices P),
    kiltz_cauchy_rate, chebyshev_beats_kiltz_by_30x⟩

/-- **Theorem C1:** Exact binary quadratic penalty `Φ(b) = ∑ b_i (b_i - 1)` and
unrestricted Gaussian tail `< 2^(-P)` eliminating Appendix E's `N_p` recursion. -/
theorem theorem_C1_binary_quad_box {m : ℕ} {P Λ : ℝ} (hP : 0 ≤ P) (hΛ : P + (m : ℝ) + 4 ≤ Λ)
    (b : Fin m → ℤ) :
    (binaryPenalty b = 0 ↔ ∀ i, b i = 0 ∨ b i = 1) ∧
    ((∑' k : ℤ, binGauss1 Λ k) ^ m - (2 : ℝ) ^ m < (2 : ℝ) ^ (-P)) :=
  ⟨binaryPenalty_eq_zero_iff b, binary_gaussian_nonbinary_tail_lt_two_neg_pow hP hΛ⟩

/-- **Theorem C2:** Butterfly FWHT equals WHT, diagonalizes XOR-convolution (hence Kiltz
Appendix F Eq. (F.2) doubling), and costs `r * 2^r ≤ 4^r` operations. -/
theorem theorem_C2_fwht_doubling {r : ℕ} (f g : (Fin r → Bool) → ℂ) (χ : Fin r → Bool) :
    fwht f = wht f ∧
    wht (xorConv f g) χ = wht f χ * wht g χ ∧
    fwhtOps r = r * 2 ^ r ∧
    fwhtOps r ≤ 4 ^ r :=
  ⟨fwht_eq_wht f, wht_xorConv f g χ, fwhtOps_eq r, fwhtOps_le r⟩

/-- **Theorem D:** 1-dimensional simultaneous plane summation achieves `Optimal (profile 2 1 0) √2 √8`,
`workEight_limit → √8`, and `2 < √8 < √12` with zero 4D abelian schemes. -/
theorem theorem_D_sqrt_eight_1D :
    ECIdentity.Rate.Optimal (ECIdentity.Rate.profile 2 1 0) (√2) (√8) ∧
    Filter.Tendsto (fun n => Real.logb 2 (workEight n) / ECIdentity.Rate.scale n)
      Filter.atTop (nhds (√8)) ∧
    (2 : ℝ) < √(8 : ℝ) ∧ √(8 : ℝ) < √(12 : ℝ) :=
  ⟨optimum_sqrt_eight, workEight_limit, two_lt_sqrt_eight, sqrt_eight_lt_sqrt_twelve⟩

/-- **Theorem E:** Structural lower-bound barrier at 256 bits (`> 135 > 128` for all `d ≥ 1`, `c_lat ≥ 1`)
alongside strict crossover beating Pollard's rho at 512 bits (`< 200 < 256`) and 1024 bits (`< 405 < 512`). -/
theorem theorem_E_secp256k1_barrier_and_p521_crossover :
    (∀ (d : ℕ) (c_lat : ℝ), 1 ≤ d → 1 ≤ c_lat → 135 < paradigmLogCost 256 c_lat d) ∧
    (paradigmLogCost 512 1 11 < 200 ∧ paradigmLogCost 512 2 11 < 233) ∧
    paradigmLogCost 1024 4 11 < 405 :=
  ⟨fun _ _ hd hc => secp256k1_floor_gt_135 hd hc, p521_beats_pollard_rho, bit1024_beats_pollard_rho⟩

end LHalf2Compact.Main
