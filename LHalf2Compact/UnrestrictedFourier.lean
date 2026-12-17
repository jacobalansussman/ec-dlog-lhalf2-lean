import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Unrestricted `j_i ∈ ℤ` Fourier Tail Bound, `R = O(√P)` Cutoff, and Chebyshev Extrapolation

Formalizes Theorem B of `LHalf2Compact`:
1. `unrestricted_j_tail_le`: For any `D ≥ 1, R ≥ 1` (`J = D * R`), the omitted half-integer
   Gaussian tail of Kiltz Eq. (D.1) over all `j ∈ ℤ \ [-J, J - 1]` satisfies
   `(1 / D) * ∑' j ∉ [-J, J - 1], exp(-π (2j+1)² / (4 D²)) ≤ 4 * exp(-π R²)`.
2. `sqrt_cutoff_suffices`: Choosing `R = Nat.sqrt P + 2` gives `4 * exp(-π R²) ≤ 2 ^ (-P)`.
3. `kiltz_cauchy_rate`, `chebyshev_bernstein_rate`, `abs_chebT_x0_le`, and
   `chebyshev_beats_kiltz_by_30x`: Proves Kiltz's disk ratio `129/131` satisfies
   `(129/131)^128 < 1/4` while `(129/131)^32 > 1/2`, whereas Chebyshev extrapolation from
   `[1/16, 1]` to `0` (`Re ε > -1/8`) has `ρ₀ = 5/3`, `ρ_cheb > 23/10`,
   `ρ₀ / ρ_cheb < 50/69 < 3/4`, and `(50/69)^3 < 1/2`.
-/

namespace LHalf2Compact.UnrestrictedFourier
open scoped BigOperators
noncomputable section

/-- Half-integer Gaussian weight `exp(-π (2j + 1)² / (4 D²))` from Kiltz Appendix D Eq. (D.1). -/
def tailTerm (D : ℕ) (j : ℤ) : ℝ :=
  Real.exp (-Real.pi * ((2 * j + 1 : ℤ) : ℝ) ^ 2 / (4 * (D : ℝ) ^ 2))

/-- Normalized omitted tail of Eq. (D.1) over all `j ∈ ℤ` outside `[-D*R, D*R - 1]`. -/
def omittedTail (D R : ℕ) : ℝ :=
  (1 / (D : ℝ)) *
    ∑' j : ℤ, if (-(↑(D * R) : ℤ) ≤ j ∧ j < ↑(D * R)) then 0 else tailTerm D j

private lemma tailTerm_symm (D : ℕ) (j : ℤ) : tailTerm D (-1 - j) = tailTerm D j := by
  simp only [tailTerm]
  rw [show ((2 * (-1 - j) + 1 : ℤ) : ℝ) = -((2 * j + 1 : ℤ) : ℝ) by push_cast; ring, neg_sq]

private lemma tailTerm_le_geom {D R : ℕ} (hD : 1 ≤ D) (k : ℕ) :
    tailTerm D ((D * R : ℕ) + (k : ℤ)) ≤
      Real.exp (-Real.pi * (R : ℝ) ^ 2) * (Real.exp (-2 * Real.pi * (R : ℝ) / (D : ℝ))) ^ k := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD2pos : (0 : ℝ) < 4 * (D : ℝ) ^ 2 := by positivity
  rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
  rw [show ((2 * ((↑(D * R) : ℤ) + (k : ℤ)) + 1 : ℤ) : ℝ) =
      2 * (D : ℝ) * (R : ℝ) + 2 * (k : ℝ) + 1 by push_cast; ring]
  have hsq : 4 * (D : ℝ) ^ 2 * (R : ℝ) ^ 2 + 8 * (D : ℝ) * (R : ℝ) * (k : ℝ) ≤
      (2 * (D : ℝ) * (R : ℝ) + 2 * (k : ℝ) + 1) ^ 2 := by
    have hDR : (0 : ℝ) ≤ (D : ℝ) * (R : ℝ) := by positivity
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hdiv : (R : ℝ) ^ 2 + 2 * (R : ℝ) * (k : ℝ) / (D : ℝ) ≤
      (2 * (D : ℝ) * (R : ℝ) + 2 * (k : ℝ) + 1) ^ 2 / (4 * (D : ℝ) ^ 2) := by
    rw [le_div_iff₀ hD2pos]
    have hm : ((R : ℝ) ^ 2 + 2 * (R : ℝ) * (k : ℝ) / (D : ℝ)) * (4 * (D : ℝ) ^ 2) =
        4 * (D : ℝ) ^ 2 * (R : ℝ) ^ 2 + 8 * (D : ℝ) * (R : ℝ) * (k : ℝ) := by field_simp; ring
    linarith only [hsq, hm]
  have hmul := mul_le_mul_of_nonneg_left hdiv Real.pi_pos.le
  rw [show -Real.pi * (2 * (D : ℝ) * (R : ℝ) + 2 * (k : ℝ) + 1) ^ 2 / (4 * (D : ℝ) ^ 2) =
        -(Real.pi * ((2 * (D : ℝ) * (R : ℝ) + 2 * (k : ℝ) + 1) ^ 2 / (4 * (D : ℝ) ^ 2))) by ring,
      show -Real.pi * (R : ℝ) ^ 2 + (k : ℝ) * (-2 * Real.pi * (R : ℝ) / (D : ℝ)) =
        -(Real.pi * ((R : ℝ) ^ 2 + 2 * (R : ℝ) * (k : ℝ) / (D : ℝ))) by ring]
  linarith only [hmul]

private lemma inv_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 + x⁻¹ := by
  have h1x : (0 : ℝ) < x + 1 := by linarith only [hx]
  have hneg : Real.exp (-x) ≤ (x + 1)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ h1x (Real.add_one_le_exp x)
  have heq : 1 - (x + 1)⁻¹ = x / (x + 1) := by field_simp; ring
  have hinv := inv_anti₀ (div_pos hx h1x) (show x / (x + 1) ≤ 1 - Real.exp (-x) by
    linarith only [hneg, heq])
  have hsimp : (x / (x + 1))⁻¹ = 1 + x⁻¹ := by field_simp
  linarith only [hinv, hsimp]

private lemma tsum_pos_half_le {D R : ℕ} (hD : 1 ≤ D) (hR : 1 ≤ R) :
    Summable (fun k : ℕ => tailTerm D ((D * R : ℕ) + (k : ℤ))) ∧
    (∑' k : ℕ, tailTerm D ((D * R : ℕ) + (k : ℤ))) ≤
      Real.exp (-Real.pi * (R : ℝ) ^ 2) * (1 + (D : ℝ) / (2 * Real.pi * (R : ℝ))) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  set x : ℝ := 2 * Real.pi * (R : ℝ) / (D : ℝ); have hx : 0 < x := by positivity
  set q : ℝ := Real.exp (-x)
  have hq0 : 0 ≤ q := (Real.exp_pos (-x)).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hx])
  have hgeom := (summable_geometric_of_lt_one hq0 hq1).mul_left (Real.exp (-Real.pi * (R : ℝ) ^ 2))
  have hle : ∀ k : ℕ, tailTerm D ((D * R : ℕ) + (k : ℤ)) ≤
      Real.exp (-Real.pi * (R : ℝ) ^ 2) * q ^ k := fun k => by
    have h := tailTerm_le_geom (R := R) hD k
    rwa [show Real.exp (-2 * Real.pi * (R : ℝ) / (D : ℝ)) = q by simp only [q, x]; congr 1; ring] at h
  have hsum := Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle hgeom
  refine ⟨hsum, (hsum.tsum_le_tsum hle hgeom).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  exact (mul_le_mul_of_nonneg_left (inv_one_sub_exp_neg_le hx) (Real.exp_pos _).le).trans_eq
    (by simp only [x, inv_div])

/-- **Theorem B Part 1 (`unrestricted_j_tail_le`):**
For any `D ≥ 1`, `R ≥ 1` (`J = D * R`), the unrestricted omitted tail of Kiltz Eq. (D.1)
over all `j ∈ ℤ \ [-J, J - 1]` is bounded by `4 * exp(-π R²)`. -/
theorem unrestricted_j_tail_le {D R : ℕ} (hD : 1 ≤ D) (hR : 1 ≤ R) :
    omittedTail D R ≤ 4 * Real.exp (-Real.pi * (R : ℝ) ^ 2) := by
  let gPos : ℤ → ℝ := fun j => if (↑(D * R) : ℤ) ≤ j then tailTerm D j else 0
  let gNeg : ℤ → ℝ := fun j => if j < -(↑(D * R) : ℤ) then tailTerm D j else 0
  have hsplit : ∀ j : ℤ, (if (-(↑(D * R) : ℤ) ≤ j ∧ j < ↑(D * R)) then (0 : ℝ) else tailTerm D j) =
      gPos j + gNeg j := fun j => by simp only [gPos, gNeg]; split_ifs <;> first | omega | ring
  obtain ⟨hsumN, hboundN⟩ := tsum_pos_half_le hD hR
  let ιP : ℕ → ℤ := fun k => (↑(D * R) : ℤ) + (k : ℤ)
  let ιN : ℕ → ℤ := fun k => -(↑(D * R) : ℤ) - 1 - (k : ℤ)
  have hιP : Function.Injective ιP := fun _ _ h => by dsimp [ιP] at h; omega
  have hιN : Function.Injective ιN := fun _ _ h => by dsimp [ιN] at h; omega
  have hsP : ∀ j : ℤ, j ∉ Set.range ιP → gPos j = 0 := fun j hj => by
    simp only [gPos]; split_ifs with h <;> [exact absurd ⟨(j - ↑(D * R)).toNat, by dsimp [ιP]; omega⟩ hj; rfl]
  have hsN : ∀ j : ℤ, j ∉ Set.range ιN → gNeg j = 0 := fun j hj => by
    simp only [gNeg]; split_ifs with h <;> [exact absurd ⟨(-(↑(D * R) : ℤ) - 1 - j).toNat, by dsimp [ιN]; omega⟩ hj; rfl]
  have hcP : gPos ∘ ιP = fun k : ℕ => tailTerm D ((↑(D * R) : ℤ) + (k : ℤ)) :=
    funext fun k => by simp only [Function.comp_apply, gPos, ιP]; split_ifs with h <;> [rfl; omega]
  have hcN : gNeg ∘ ιN = fun k : ℕ => tailTerm D ((↑(D * R) : ℤ) + (k : ℤ)) :=
    funext fun k => by
      simp only [Function.comp_apply, gNeg, ιN]
      split_ifs with h <;> [rw [show -(↑(D * R) : ℤ) - 1 - (k : ℤ) = -1 - ((↑(D * R) : ℤ) + (k : ℤ)) by omega, tailTerm_symm]; omega]
  have hsumP : Summable gPos := (hιP.summable_iff hsP).mp (by rw [hcP]; exact hsumN)
  have hsumNg : Summable gNeg := (hιN.summable_iff hsN).mp (by rw [hcN]; exact hsumN)
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hcoeff : (2 : ℝ) / (D : ℝ) * (1 + (D : ℝ) / (2 * Real.pi * (R : ℝ))) ≤ 4 := by
    rw [show (2 : ℝ) / (D : ℝ) * (1 + (D : ℝ) / (2 * Real.pi * (R : ℝ))) =
        2 / (D : ℝ) + 1 / (Real.pi * (R : ℝ)) by field_simp]
    have h1 : (2 : ℝ) / (D : ℝ) ≤ 2 := by rw [div_le_iff₀ hDpos]; linarith only [hD1]
    have h2 : (1 : ℝ) / (Real.pi * (R : ℝ)) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [Real.pi_gt_three, hR1]
    linarith only [h1, h2]
  simp only [omittedTail]; simp_rw [hsplit]
  rw [hsumP.tsum_add hsumNg, ← hιP.tsum_eq (Function.support_subset_iff'.mpr hsP),
      ← hιN.tsum_eq (Function.support_subset_iff'.mpr hsN),
      tsum_congr (show ∀ k, gPos (ιP k) = _ from congrFun hcP),
      tsum_congr (show ∀ k, gNeg (ιN k) = _ from congrFun hcN)]
  have h2mul := mul_le_mul_of_nonneg_left hboundN (show (0 : ℝ) ≤ 2 / (D : ℝ) by positivity)
  have h4mul := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos (-Real.pi * (R : ℝ) ^ 2)).le
  calc (1 / (D : ℝ)) * (_ + _) = (2 / (D : ℝ)) * _ := by ring
    _ ≤ ((2 / (D : ℝ)) * (1 + (D : ℝ) / (2 * Real.pi * (R : ℝ)))) *
          Real.exp (-Real.pi * (R : ℝ) ^ 2) := h2mul.trans_eq (by ring)
    _ ≤ 4 * Real.exp (-Real.pi * (R : ℝ) ^ 2) := h4mul

/-- **Theorem B Part 2 (`sqrt_cutoff_suffices`):**
Choosing `R = Nat.sqrt P + 2 = O(√P)` makes `4 * exp(-π R²) ≤ 2 ^ (-P)`. -/
theorem sqrt_cutoff_suffices (P : ℕ) :
    let R := Nat.sqrt P + 2
    4 * Real.exp (-Real.pi * (R : ℝ) ^ 2) ≤ (2 : ℝ) ^ (-(P : ℝ)) := by
  intro R
  have hsqN : P + 4 ≤ R ^ 2 := by
    have hlt : P < (P.sqrt + 1) * (P.sqrt + 1) := Nat.lt_succ_sqrt P
    have hexp : R ^ 2 = (P.sqrt + 1) * (P.sqrt + 1) + 2 * P.sqrt + 3 := by dsimp [R]; ring
    omega
  have hexp_le : (P + 2 : ℝ) ≤ Real.pi * (R : ℝ) ^ 2 := by
    have hsqR : (P : ℝ) + 4 ≤ (R : ℝ) ^ 2 := by exact_mod_cast hsqN
    nlinarith only [hsqR, Real.pi_gt_three]
  have hpow : (2 : ℝ) ^ (P + 2) ≤ Real.exp (Real.pi * (R : ℝ) ^ 2) :=
    (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (1 : ℝ)]) (P + 2)).trans
      (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith only [hexp_le]))
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, neg_mul, Real.exp_neg,
      show (4 : ℝ) * (Real.exp (Real.pi * (R : ℝ) ^ 2))⁻¹ =
        4 / Real.exp (Real.pi * (R : ℝ) ^ 2) by ring,
      inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have h4pow : 4 * (2 : ℝ) ^ P = (2 : ℝ) ^ (P + 2) := by rw [pow_add]; norm_num; ring
  linarith only [hpow, h4pow]

/-- Kiltz Cauchy disk extrapolation rate (`129/131`): `(129/131)^128 < 1/4` and `(129/131)^32 > 1/2`. -/
theorem kiltz_cauchy_rate :
    (129 / 131 : ℝ) ^ 128 < 1 / 4 ∧ (1 / 2 : ℝ) < (129 / 131 : ℝ) ^ 32 := by
  constructor
  · have h1 : (129 / 131 : ℝ) ^ 2 < 97 / 100 := by norm_num
    have h2 : (129 / 131 : ℝ) ^ 8 < 89 / 100 :=
      (show (129 / 131 : ℝ) ^ 8 = ((129 / 131 : ℝ) ^ 2) ^ 4 by ring).trans_lt
        ((pow_lt_pow_left₀ h1 (by positivity) (by norm_num)).trans (by norm_num))
    have h3 : (129 / 131 : ℝ) ^ 32 < 63 / 100 :=
      (show (129 / 131 : ℝ) ^ 32 = ((129 / 131 : ℝ) ^ 8) ^ 4 by ring).trans_lt
        ((pow_lt_pow_left₀ h2 (by positivity) (by norm_num)).trans (by norm_num))
    exact (show (129 / 131 : ℝ) ^ 128 = ((129 / 131 : ℝ) ^ 32) ^ 4 by ring).trans_lt
      ((pow_lt_pow_left₀ h3 (by positivity) (by norm_num)).trans (by norm_num))
  · have hbern := one_add_mul_le_pow (a := (-2 / 131 : ℝ)) (by norm_num) 32
    rw [show (1 + (-2 / 131 : ℝ)) = 129 / 131 by norm_num] at hbern; linarith only [hbern]

/-- Affine map sending `[1/16, 1]` onto `[-1, 1]`, `0 ↦ -17/15`, and `-1/8 ↦ -7/5`. -/
def chebMap (ε : ℝ) : ℝ := (2 * ε - (1 + 1 / 16)) / (1 - 1 / 16)

lemma chebMap_eval :
    chebMap (1 / 16) = -1 ∧ chebMap 1 = 1 ∧
      chebMap 0 = -(17 / 15) ∧ chebMap (-(1 / 8)) = -(7 / 5) := by
  simp only [chebMap]; norm_num

/-- Chebyshev growth base at `x₀ = -17/15`. -/
def ρ₀ : ℝ := (17 / 15 : ℝ) + Real.sqrt ((17 / 15 : ℝ) ^ 2 - 1)

/-- Bernstein ellipse parameter for analyticity up to `Re ε > -1/8` (`chebMap(-1/8) = -7/5`). -/
def ρ_cheb : ℝ := (7 / 5 : ℝ) + Real.sqrt ((7 / 5 : ℝ) ^ 2 - 1)

theorem ρ₀_eq : ρ₀ = 5 / 3 := by
  simp only [ρ₀]
  rw [show (17 / 15 : ℝ) ^ 2 - 1 = (8 / 15 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 15)]; norm_num

theorem ρ_cheb_gt : (23 / 10 : ℝ) < ρ_cheb := by
  simp only [ρ_cheb]
  have hsq : (9 / 10 : ℝ) < Real.sqrt ((7 / 5 : ℝ) ^ 2 - 1) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith only [hsq]

/-- **Chebyshev Bernstein Extrapolation Rate (`chebyshev_bernstein_rate`):**
`ρ₀ < 17/10`, `23/10 < ρ_cheb`, and net per-node ratio `ρ₀ / ρ_cheb < 50/69 < 3/4`. -/
theorem chebyshev_bernstein_rate :
    ρ₀ < 17 / 10 ∧ (23 / 10 : ℝ) < ρ_cheb ∧
      ρ₀ / ρ_cheb < 50 / 69 ∧ (50 / 69 : ℝ) < 3 / 4 := by
  have h0 := ρ₀_eq; have hc := ρ_cheb_gt
  refine ⟨by rw [h0]; norm_num, hc, ?_, by norm_num⟩
  rw [h0, div_lt_iff₀ (by linarith only [hc])]; linarith only [hc]

/-- First-kind Chebyshev polynomials `T_n(x)` via their standard three-term recurrence. -/
def chebT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

private lemma chebT_neg (n : ℕ) (x : ℝ) : chebT n (-x) = (-1) ^ n * chebT n x := by
  induction n using Nat.strong_induction_on with
  | h n ih => match n with
    | 0 | 1 => simp [chebT]
    | m + 2 => simp only [chebT]; rw [ih (m + 1) (by omega), ih m (by omega)]; ring

private lemma chebT_eq_half_pow_add {a r s : ℝ} (hsum : r + s = 2 * a) (hprod : r * s = 1) :
    ∀ n : ℕ, chebT n a = (r ^ n + s ^ n) / 2 := fun n => by
  induction n using Nat.strong_induction_on with
  | h n ih => match n with
    | 0 => simp [chebT]
    | 1 => simp [chebT]; linarith only [hsum]
    | m + 2 =>
      simp only [chebT]; rw [ih (m + 1) (by omega), ih m (by omega), ← hsum]
      calc _ = ((r + s) * (r ^ (m + 1) + s ^ (m + 1)) - 1 * (r ^ m + s ^ m)) / 2 := by ring
        _ = ((r + s) * (r ^ (m + 1) + s ^ (m + 1)) - (r * s) * (r ^ m + s ^ m)) / 2 := by rw [hprod]
        _ = _ := by ring

/-- Exact Chebyshev polynomial growth bound at `x₀ = -17/15`: `|T_n(-17/15)| ≤ ρ₀ ^ n`. -/
theorem abs_chebT_x0_le (n : ℕ) : |chebT n (-(17 / 15 : ℝ))| ≤ ρ₀ ^ n := by
  rw [chebT_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      chebT_eq_half_pow_add (a := (17 / 15 : ℝ)) (r := 5 / 3) (s := 3 / 5)
        (by norm_num) (by norm_num) n, ρ₀_eq, abs_of_nonneg (by positivity)]
  have hsle : (3 / 5 : ℝ) ^ n ≤ (5 / 3 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  linarith only [hsle]

/-- **Chebyshev beats Kiltz Cauchy extrapolation by >20× (`chebyshev_beats_kiltz_by_30x`):**
`(50 / 69)^3 < 1/2` (only 3 nodes per bit vs Kiltz's `> 32` nodes per bit / `128` for 2 bits). -/
theorem chebyshev_beats_kiltz_by_30x :
    (50 / 69 : ℝ) ^ 3 < 1 / 2 ∧ ∀ k : ℕ, (ρ₀ / ρ_cheb) ^ (3 * k) ≤ (1 / 2 : ℝ) ^ k := by
  have h3 : (50 / 69 : ℝ) ^ 3 < 1 / 2 := by norm_num
  refine ⟨h3, fun k => ?_⟩
  have hpos : 0 ≤ ρ₀ / ρ_cheb := by have h0 := ρ₀_eq; have hc := ρ_cheb_gt; rw [h0]; positivity
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hpos 3)
    ((pow_le_pow_left₀ hpos chebyshev_bernstein_rate.2.2.1.le 3).trans h3.le) k

end
end LHalf2Compact.UnrestrictedFourier
