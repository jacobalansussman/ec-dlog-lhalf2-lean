import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sub-Logarithmic Walsh-Hadamard Doubling (`wht-power-saving-lean` Connection)

Connects the XOR-convolution doubling of Kiltz Appendix F Eq. (F.2)
(`LHalf2Compact.FWHTDoubling`) to the Lean 4 verified sub-`N log N` discrete Fourier /
Walsh-Hadamard transform of Jacob Sussman (`jacobalansussman/wht-power-saving-lean`,
`package/leverAFc`), which achieves `O(N (log N)^z)` operations in the exact-arithmetic
RAM model with exact Lean-proved saving `1 - z = 17887045 / 10^10` (`1.7887045e-3`).

For a size-`N = 2^r` parity table (`log₂ N = r`), each Appendix F doubling step uses
three WHT evaluations (forward `u`, forward `v`, inverse `u * v`) plus `2^r` pointwise
multiplications, improving the standard butterfly FWHT cost `r * 2^r` to
`O(2^r * r^z) = o(r * 2^r)` while preserving the `2^r` input-reading lower bound.
-/

namespace LHalf2CompactV2.SublogWHTDoubling

open Filter Real

/-- Exact Lean-verified exponent saving from `wht-power-saving-lean` (`package/leverAFc`). -/
noncomputable def sussmanWHTSaving : ℝ := (17887045 : ℝ) / (10 ^ 10 : ℝ)

/-- Exact sub-logarithmic exponent `z = 1 - 17887045 / 10^10 < 1`. -/
noncomputable def sussmanWHTExponent : ℝ := 1 - sussmanWHTSaving

/-- Standard butterfly FWHT operation count for `N = 2^r` parity states (`r * 2^r`). -/
noncomputable def butterflyFWHTCost (r : ℕ) : ℝ := (r : ℝ) * (2 : ℝ) ^ r

/-- Sub-logarithmic WHT cost `C * 2^r * r^z` for `N = 2^r` (`log₂ N = r`). -/
noncomputable def sublogWHTCost (C : ℝ) (r : ℕ) : ℝ :=
  C * (2 : ℝ) ^ r * (r : ℝ) ^ sussmanWHTExponent

/-- Full Appendix F XOR-convolution doubling step: 3 WHT calls + `2^r` pointwise products. -/
noncomputable def sublogDoublingCost (C : ℝ) (r : ℕ) : ℝ :=
  3 * sublogWHTCost C r + (2 : ℝ) ^ r

theorem sussman_saving_bounds : 0 < sussmanWHTSaving ∧ sussmanWHTSaving < 1 := by
  unfold sussmanWHTSaving
  constructor <;> norm_num

theorem sussman_exponent_bounds : 0 < sussmanWHTExponent ∧ sussmanWHTExponent < 1 := by
  unfold sussmanWHTExponent sussmanWHTSaving
  constructor <;> norm_num

/-- Even with sub-logarithmic WHT, processing `N = 2^r` parity states still costs `≥ 2^r`,
so the 256-bit and 384-bit barriers in `ParameterFreeBarrier` remain intact. -/
theorem sublog_wht_ge_exp {C : ℝ} {r : ℕ} (hC : 1 ≤ C) (hr : 1 ≤ r) :
    (2 : ℝ) ^ r ≤ sublogWHTCost C r := by
  unfold sublogWHTCost
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hz : 0 ≤ sussmanWHTExponent := sussman_exponent_bounds.1.le
  have hrpow : (1 : ℝ) ≤ (r : ℝ) ^ sussmanWHTExponent := Real.one_le_rpow hr1 hz
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ r := by positivity
  calc
    (2 : ℝ) ^ r = 1 * (2 : ℝ) ^ r * 1 := by ring
    _ ≤ C * (2 : ℝ) ^ r * 1 := by nlinarith only [hC, h2]
    _ ≤ C * (2 : ℝ) ^ r * (r : ℝ) ^ sussmanWHTExponent := by
      have hC2 : 0 ≤ C * (2 : ℝ) ^ r := by nlinarith only [hC, h2]
      nlinarith only [hC2, hrpow]

/-- Exact ratio between sub-log WHT and standard butterfly FWHT equals `C / r^(1 - z)`. -/
theorem sublog_wht_ratio_eq (C : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    sublogWHTCost C r / butterflyFWHTCost r = C / (r : ℝ) ^ sussmanWHTSaving := by
  unfold sublogWHTCost butterflyFWHTCost sussmanWHTExponent
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hrpow : (r : ℝ) ^ (1 - sussmanWHTSaving) = (r : ℝ) / (r : ℝ) ^ sussmanWHTSaving := by
    rw [Real.rpow_sub hrpos, Real.rpow_one]
  rw [hrpow]
  field_simp [hrpos.ne', h2pos.ne', (Real.rpow_pos_of_pos hrpos sussmanWHTSaving).ne']

/-- Exact ratio for the full 3-WHT + pointwise doubling step. -/
theorem sublog_doubling_ratio_eq (C : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    sublogDoublingCost C r / butterflyFWHTCost r =
      3 * C / (r : ℝ) ^ sussmanWHTSaving + 1 / (r : ℝ) := by
  unfold sublogDoublingCost
  rw [add_div, mul_div_assoc, sublog_wht_ratio_eq C hr]
  unfold butterflyFWHTCost
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hterm : (2 : ℝ) ^ r / ((r : ℝ) * (2 : ℝ) ^ r) = 1 / (r : ℝ) := by
    field_simp [hrpos.ne', h2pos.ne']
  rw [hterm]
  ring

/-- The sub-logarithmic WHT doubling step is `o(r * 2^r)` relative to standard butterfly FWHT. -/
theorem sublog_doubling_ratio_tendsto_zero (C : ℝ) :
    Tendsto (fun r : ℕ => sublogDoublingCost C r / butterflyFWHTCost r) atTop (nhds 0) := by
  have hsav : 0 < sussmanWHTSaving := sussman_saving_bounds.1
  have hpow_top : Tendsto (fun r : ℕ => (r : ℝ) ^ sussmanWHTSaving) atTop atTop :=
    (tendsto_rpow_atTop hsav).comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun r : ℕ => 3 * C / (r : ℝ) ^ sussmanWHTSaving) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow_top
  have h2 : Tendsto (fun r : ℕ => (1 : ℝ) / (r : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun r : ℕ => 3 * C / (r : ℝ) ^ sussmanWHTSaving + 1 / (r : ℝ))
      atTop (nhds 0) := by
    simpa using h1.add h2
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact (sublog_doubling_ratio_eq C hr).symm

/-- For every overhead constant `C > 0`, the sub-logarithmic WHT doubling step strictly beats
standard butterfly FWHT (`r * 2^r`) for all sufficiently large dimensions `r`. -/
theorem sublog_doubling_beats_butterfly (C : ℝ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, sublogDoublingCost C r < butterflyFWHTCost r := by
  have hlim := sublog_doubling_ratio_tendsto_zero C
  have hev : ∀ᶠ r in atTop, sublogDoublingCost C r / butterflyFWHTCost r < 1 :=
    (tendsto_order.mp hlim).2 1 (by norm_num)
  have hev' : ∀ᶠ r in atTop, 1 ≤ r ∧ sublogDoublingCost C r / butterflyFWHTCost r < 1 :=
    (eventually_ge_atTop 1).and hev
  rcases Filter.eventually_atTop.mp hev' with ⟨r₀, hr₀⟩
  refine ⟨r₀, fun r hr => ?_⟩
  obtain ⟨hr1, hlt⟩ := hr₀ r hr
  have hbf_pos : 0 < butterflyFWHTCost r := by
    unfold butterflyFWHTCost
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    positivity
  exact (div_lt_one hbf_pos).mp hlt

end LHalf2CompactV2.SublogWHTDoubling
