import LHalf2.SingleLevelLayout
import Sqrt12.JointWindows
import Sqrt12.JointWindowPT
import Sqrt12.InnerStepPT

/-!
# Kiltz Single-Level Scale-Group & Budget Definitions (`ExactSumBudgets_P1`)

Provides `nat_size_le_of_overheadTwo`, `dTwo_le_dSqrt12`, the dyadic scale-group theorem
`kiltz_scale_pow_dim_le`, `kiltz_maxGaussDim_pow_le_overhead`, and the uniform `D^*` input
budget predicate `KiltzBoxInputBudget`.
-/

namespace LHalf2.ExactSumTM

open Finset BigOperators Real
open ECSolve.TraceCRT.BinaryPT
open ECIdentity.Rate
open Sqrt12.NodeTypes Sqrt12.JointWindows Sqrt12.NodeInputBridge Sqrt12.ModularShell
open LHalf2.RateTwo LHalf2.SingleLevelLayout

theorem nat_size_le_of_overheadTwo {n x : ℕ} {C : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ C)
    (hx : (x : ℝ) ≤ overheadTwo C n) : (x.size : ℝ) ≤ (C + 1) * √(n : ℝ) := by
  have hsq1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  by_cases h0 : x.size = 0
  · rw [h0]; simp; positivity
  · have hpow : (2 : ℝ) ^ ((x.size - 1 : ℕ) : ℝ) ≤ (x : ℝ) := by
      rw [Real.rpow_natCast]
      have hnat : 2 ^ (x.size - 1) ≤ x := by
        by_contra hlt; push Not at hlt; have := Nat.size_le.mpr hlt; omega
      exact_mod_cast hnat
    have hexp := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp (hpow.trans hx)
    rw [Nat.cast_sub (by omega : 1 ≤ x.size), Nat.cast_one] at hexp
    linarith only [hexp, hsq1]

theorem dTwo_le_dSqrt12 (n : ℕ) : dTwo n ≤ SqrtTwelveRate.d n := by
  unfold dTwo SqrtTwelveRate.d
  apply Nat.ceil_mono
  have h2 : (2 : ℝ) ≤ √(12 : ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  exact mul_le_mul_of_nonneg_right h2 (by unfold ECIdentity.Rate.raw; positivity)

/-- **Dyadic scale-group factor bound for `dTwo n` (`kiltz_scale_pow_dim_le`):**
For any `C₀ ≥ 1` and `n ≥ 4`,
`(C₀ * scale n) ^ (dTwo n) ≤ overheadTwo (4 * logb 2 C₀ + 16) n * n^(dTwo n / 2)`. -/
theorem kiltz_scale_pow_dim_le {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {n : ℕ} (hn : 4 ≤ n) :
    (C₀ * scale n) ^ (dTwo n) ≤
      overheadTwo (4 * logb 2 C₀ + 16) n * (n : ℝ) ^ ((dTwo n : ℝ) / 2) := by
  have hn1 : 1 < n := by omega
  have hnpos : (0 : ℝ) < n := by positivity
  have hlog1 : 1 ≤ logb 2 (n : ℝ) := log₂_ge_one hn1
  have hlogpos : 0 < logb 2 (n : ℝ) := by linarith only [hlog1]
  have hd_le : (dTwo n : ℝ) ≤ 4 * √(n : ℝ) / √(logb 2 (n : ℝ)) + 1 := by
    have h1 : (dTwo n : ℝ) < 2 * raw n + 1 := Nat.ceil_lt_add_one (by unfold raw; positivity)
    have hraw : raw n ≤ √(n : ℝ) / √(logb 2 (n : ℝ)) := by
      unfold raw; rw [Real.sqrt_div hnpos.le]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hlogpos)
        (Real.sqrt_le_sqrt (log₂_le_clog n))
    have hnn : 0 ≤ √(n : ℝ) / √(logb 2 (n : ℝ)) := by positivity
    rw [mul_div_assoc]; linarith only [h1, hraw, hnn]
  have hscale : scale n = √(n : ℝ) * √(logb 2 (n : ℝ)) := Real.sqrt_mul hnpos.le _
  have hsqrt_pow : (√(n : ℝ)) ^ (dTwo n) = (n : ℝ) ^ ((dTwo n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; congr 1; ring
  rw [hscale, mul_comm (√(n : ℝ)), ← mul_assoc, mul_pow, hsqrt_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hbase_pos : 0 < C₀ * √(logb 2 (n : ℝ)) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hbase_pos,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  unfold overheadTwo
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Real.logb_mul (by linarith only [hC₀]) (Real.sqrt_pos.mpr hlogpos).ne',
    Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hlogpos]
  have hC_nn : 0 ≤ logb 2 C₀ := Real.logb_nonneg (by norm_num) hC₀
  have hd3 := dTwo_le_three_sqrt hn
  have hterm1 : (dTwo n : ℝ) * logb 2 C₀ ≤ 4 * √(n : ℝ) * logb 2 C₀ :=
    mul_le_mul_of_nonneg_right (by linarith only [hd3, Real.sqrt_nonneg (n : ℝ)]) hC_nn
  have hll := log₂_log₂_le hn1
  have hterm2 : (dTwo n : ℝ) * ((1 / 2 : ℝ) * logb 2 (logb 2 (n : ℝ))) ≤ 16 * √(n : ℝ) := by
    have h1 := mul_le_mul hd_le (show (1 / 2 : ℝ) * logb 2 (logb 2 (n : ℝ)) ≤ 2 * √(logb 2 (n : ℝ)) by linarith only [hll])
      (mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) hlog1)) (by positivity)
    have hcancel : (4 * √(n : ℝ) / √(logb 2 (n : ℝ)) + 1) * (2 * √(logb 2 (n : ℝ))) =
        8 * √(n : ℝ) + 2 * √(logb 2 (n : ℝ)) := by field_simp; ring
    have hsqlog_le : √(logb 2 (n : ℝ)) ≤ 2 * √(n : ℝ) := by
      have hle : logb 2 (n : ℝ) ≤ 4 * (n : ℝ) := by have := log₂_le_self n; linarith only [this, hnpos]
      calc √(logb 2 (n : ℝ)) ≤ √(4 * (n : ℝ)) := Real.sqrt_le_sqrt hle
        _ = 2 * √(n : ℝ) := by rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith only [h1, hcancel, hsqlog_le, Real.sqrt_nonneg (n : ℝ)]
  linarith only [hterm1, hterm2]

theorem kiltz_maxGaussDim_pow_le_overhead {n C_j : ℕ} (hn : 16 ≤ n) (hCj : 1 ≤ C_j)
    (inp : NodeInput) (hdim : (inp.dim : ℝ) ≤ 15 * √(n : ℝ))
    (haff : inp.affIntervals.length ≤ dTwo n)
    (hjw : 2 * inp.jwBoxBound < 2 ^ (C_j * Nat.clog 2 n)) :
    ((2 ^ (4 * inp.maxGaussDim) : ℕ) : ℝ) ≤ overheadTwo (3800 + 256 * (C_j : ℝ)) n := by
  have h120 : (inp.dim : ℝ) ≤ 120 * √(n : ℝ) := by linarith only [hdim, Real.sqrt_nonneg (n : ℝ)]
  exact maxGaussDim_pow_le_overhead hn hCj inp h120 (haff.trans (dTwo_le_dSqrt12 n)) hjw

/-- Uniform `D^* = overheadTwo C_in n` input budget hypotheses for one Kiltz Lemma 2.1 box. -/
structure KiltzBoxInputBudget (n : ℕ) (C_in : ℝ) (S : KiltzBoxSpec) (p e m : ℕ)
    (fRem : List ℕ) (bases : List BaseTermData) (totalExpBound : ℕ) : Prop where
  hC : 1 ≤ C_in
  hd : S.d = dTwo n
  hg : S.g = gTwo n
  hA : S.A = ATwo n
  hV_ov : ((S.V_top + 1 : ℕ) : ℝ) ≤ overheadTwo C_in n
  hlo_lt : ∀ i, S.lo i < S.hi i
  hlo_abs : ∀ i, (S.lo i).natAbs ≤ YTwo n
  hlen_le : ∀ i, (S.hi i - S.lo i).toNat ≤ YTwo n
  hp : p.Prime
  he : 1 ≤ e
  hm : 1 ≤ m
  hf_len : fRem.length = m
  hf_lt : ∀ x ∈ fRem, x < p ^ e
  hm_ov : (m : ℝ) ≤ overheadTwo C_in n
  hM0_sz : ((max (p ^ e) 1).size : ℝ) ≤ overheadTwo C_in n
  hb_len : ∀ b ∈ bases, b.poly.length ≤ m
  hb_lt : ∀ b ∈ bases, ∀ c ∈ b.poly, c < p ^ e
  hb_count : (bases.length : ℝ) ≤ overheadTwo C_in n
  hb_exp_w : ∀ b ∈ bases, ((encode b.exp).width : ℝ) ≤ overheadTwo C_in n
  hteb_ov : (totalExpBound : ℝ) ≤ overheadTwo C_in n
  hb_pos : ∀ z : Fin S.dim → ℤ,
    (buildKiltzNodeInput S p e m fRem bases totalExpBound).inQuadRegion z →
    ∀ b ∈ bases, 1 ≤ b.exp.evalZ S.dim z
  hb_sum : ∀ z : Fin S.dim → ℤ,
    (buildKiltzNodeInput S p e m fRem bases totalExpBound).inQuadRegion z →
    (bases.map fun b => (b.exp.evalZ S.dim z).toNat).sum ≤ totalExpBound

noncomputable def budgetLogConst (C_in : ℝ) : ℕ :=
  Nat.clog 2 (⌈C_in⌉₊ + 20) + 10

end LHalf2.ExactSumTM
