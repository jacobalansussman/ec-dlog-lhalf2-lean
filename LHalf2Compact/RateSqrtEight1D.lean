import ECIdentity.Rate
import ECSolve.Specification

/-!
# Theorem D: 1-Dimensional Simultaneous Plane Summation (`L[1/2, √8]`)
Runs purely on the 1D elliptic curve `E` (no 4D abelian schemes / Siegel modular forms),
achieving asymptotic rate `L[1/2, √8]` (strictly between `2` and `√12`).
-/

namespace LHalf2Compact.RateSqrtEight1D

open ECIdentity.Rate Filter Real

noncomputable section

def dEight (n : ℕ) : ℕ := ⌈√2 * raw n⌉₊
def aEight (n : ℕ) : ℕ := smallDim n
def gEight (n : ℕ) : ℕ := ⌈(aEight n : ℝ) / dEight n⌉₊
def kEight (n : ℕ) : ℕ := ⌈(n : ℝ) / (2 * aEight n)⌉₊
def AEight (n : ℕ) : ℕ := 2 ^ kEight n
def BEight (n : ℕ) : ℕ := AEight n ^ 2 + 1
def YEight (n : ℕ) : ℕ := BEight n ^ gEight n
def workEight (n : ℕ) : ℝ := twoCosts (YEight n) (dEight n) n 2 1 0
def nodeTimeEight (n : ℕ) : ℝ := (YEight n : ℝ) ^ 2 * (n : ℝ) ^ (dEight n : ℝ)
def overheadEight (C : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ (C * √(n : ℝ))
def totalEight (C : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ (C * √(n : ℝ)) * workEight n

theorem dimension_eight (n : ℕ) :
    dEight n = ⌈√(2 * (n : ℝ) / Nat.clog 2 n)⌉₊ := by
  rw [dEight, raw, mul_div_assoc, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

theorem tuning_eight : Tuning dEight (√2) :=
  ceiling_tuning (by positivity : (0 : ℝ) < √2)

theorem aEight_pos {n : ℕ} (hn : 1 < n) : 0 < (aEight n : ℝ) :=
  (sqrt_pos_of_pos (by positivity : (0 : ℝ) < n)).trans_le (Nat.le_ceil _)

theorem kEight_pos {n : ℕ} (hn : 1 < n) : 0 < kEight n := by
  have ha := aEight_pos hn
  exact Nat.ceil_pos.mpr (by positivity : 0 < (n : ℝ) / (2 * aEight n))

theorem BEight_odd {n : ℕ} (hn : 1 < n) : Odd (BEight n) := by
  have hk : kEight n ≠ 0 := (kEight_pos hn).ne'
  have hA : Even (AEight n) := (show Even (2 : ℕ) from ⟨1, rfl⟩).pow_of_ne_zero hk
  exact (hA.pow_of_ne_zero (by decide : 2 ≠ 0)).add_odd odd_one

theorem YEight_pos (n : ℕ) : 0 < YEight n := by unfold YEight BEight; positivity

theorem YEight_pow_dEight_gt {n : ℕ} (hn : 1 < n) : 2 ^ n < YEight n ^ dEight n := by
  have ha := aEight_pos hn
  have hd := tuning_eight.dim_pos hn
  have hka : n ≤ 2 * kEight n * aEight n := by
    have h : (n : ℝ) ≤ (kEight n : ℝ) * (2 * aEight n) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * aEight n)).mp (Nat.le_ceil _)
    have h' : (n : ℝ) ≤ ((2 * kEight n * aEight n : ℕ) : ℝ) := by push_cast; linarith only [h]
    exact_mod_cast h'
  have hgd : aEight n ≤ gEight n * dEight n := by
    have h : (aEight n : ℝ) ≤ (gEight n : ℝ) * dEight n :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < dEight n)).mp (Nat.le_ceil _)
    exact_mod_cast h
  have hha : 0 < aEight n := by exact_mod_cast ha
  calc
    2 ^ n ≤ 2 ^ (2 * kEight n * aEight n) := Nat.pow_le_pow_right (by decide) hka
    _ = (AEight n ^ 2) ^ aEight n := by
      rw [AEight, ← pow_mul, ← pow_mul]
      congr 1
      ring
    _ < BEight n ^ aEight n := Nat.pow_lt_pow_left (Nat.lt_succ_self _) hha.ne'
    _ ≤ BEight n ^ (gEight n * dEight n) := Nat.pow_le_pow_right (by unfold BEight; omega) hgd
    _ = YEight n ^ dEight n := by rw [YEight, pow_mul]

theorem small_bounds_eight {n : ℕ} (hn : 1 < n) :
    (n : ℝ) / aEight n ≤ logb 2 (BEight n) ∧ logb 2 (BEight n) ≤ (n : ℝ) / aEight n + 3 := by
  have ha := aEight_pos hn
  have e : 2 * ((n : ℝ) / (2 * aEight n)) = (n : ℝ) / aEight n := by field_simp
  have hlo : (n : ℝ) / aEight n ≤ 2 * kEight n := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  have hhi : (kEight n : ℝ) < (n : ℝ) / (2 * aEight n) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h0 : 0 < (AEight n : ℝ) ^ 2 := by unfold AEight; positivity
  have h1 : (1 : ℝ) ≤ (AEight n : ℝ) ^ 2 := by
    exact_mod_cast (show 1 ≤ AEight n ^ 2 from Nat.one_le_pow _ _ (by unfold AEight; positivity))
  have hlog : logb 2 ((AEight n : ℝ) ^ 2) = 2 * kEight n := by
    simp only [AEight, Nat.cast_pow, Nat.cast_ofNat, logb_pow, log₂_two, mul_one]
  rw [BEight, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  constructor
  · rw [← hlog] at hlo
    exact hlo.trans (logb_le_logb_of_le (by norm_num) h0 (by linarith only []))
  · have hc := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (show (AEight n : ℝ) ^ 2 + 1 ≤ 2 * (AEight n : ℝ) ^ 2 by linarith only [h1])
    rw [logb_mul (by norm_num) h0.ne', log₂_two, hlog] at hc
    linarith only [hc, hhi, e]

theorem grouped_bounds_eight {n : ℕ} (hn : 1 < n) :
    (n : ℝ) / dEight n ≤ logb 2 (YEight n) ∧
    logb 2 (YEight n) ≤ (n : ℝ) / dEight n + 4 * √(n : ℝ) + 6 := by
  have ha : √(n : ℝ) ≤ (aEight n : ℝ) := Nat.le_ceil _
  have ha' : (aEight n : ℝ) < √(n : ℝ) + 1 := Nat.ceil_lt_add_one (sqrt_nonneg _)
  have hap := aEight_pos hn
  have hd := tuning_eight.dim_pos hn
  have hratio : (n : ℝ) / aEight n ≤ √(n : ℝ) := by
    apply (div_le_iff₀ hap).mpr
    exact (mul_self_sqrt (by positivity : 0 ≤ (n : ℝ))).symm.le.trans
      (mul_le_mul_of_nonneg_left ha (sqrt_nonneg _))
  have hAr : (aEight n : ℝ) / dEight n ≤ aEight n := div_le_self hap.le (by exact_mod_cast hd)
  have hprod : (aEight n : ℝ) / dEight n * ((n : ℝ) / aEight n) = (n : ℝ) / dEight n := by
    field_simp
  obtain ⟨hlo, hhi⟩ := small_bounds_eight hn
  rw [YEight, Nat.cast_pow, logb_pow]
  constructor
  · rw [← hprod]
    exact mul_le_mul (Nat.le_ceil _) hlo (by positivity) (by positivity)
  · calc
      _ ≤ ((aEight n : ℝ) / dEight n + 1) * ((n : ℝ) / aEight n + 3) :=
        mul_le_mul (Nat.ceil_lt_add_one (by positivity : 0 ≤ (aEight n : ℝ) / dEight n)).le
          hhi ((show 0 ≤ (n : ℝ) / aEight n by positivity).trans hlo) (by positivity)
      _ = (n : ℝ) / dEight n + (n : ℝ) / aEight n + 3 * ((aEight n : ℝ) / dEight n) + 3 := by
        rw [← hprod]
        ring
      _ ≤ _ := by linarith only [hratio, hAr, ha']

theorem grouped_limit_eight :
    Tendsto (fun n => logb 2 (YEight n) / scale n) atTop (nhds (√2)⁻¹) := by
  have hhi := (tuning_eight.quotient_ratio.add (sqrt_over_scale.const_mul 4)).add
    (scale_atTop.const_div_atTop 6)
  rw [mul_zero, add_zero, add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tuning_eight.quotient_ratio hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (grouped_bounds_eight hn).1 (sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    rw [← mul_div_assoc, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (grouped_bounds_eight hn).2 (sqrt_nonneg _)

theorem optimum_sqrt_eight : Optimal (profile 2 1 0) (√2) (√8) := by
  apply profile_optimal (by positivity) (by norm_num) _ (by norm_num) (by positivity)
  · rw [sq_sqrt (by norm_num)]; norm_num
  · rw [sq_sqrt (by norm_num)]; norm_num

theorem workEight_eq_nodeTimeEight_add_one (n : ℕ) :
    workEight n = nodeTimeEight n + 1 := by
  have h2 (z : ℝ) : z ^ (2 : ℝ) = z ^ 2 := by exact_mod_cast Real.rpow_natCast z 2
  unfold workEight twoCosts nodeTimeEight
  rw [h2, Real.rpow_zero, one_mul]

theorem nodeTimeEight_le_workEight (n : ℕ) : nodeTimeEight n ≤ workEight n := by
  rw [workEight_eq_nodeTimeEight_add_one]; linarith only []

theorem workEight_limit :
    Tendsto (fun n => logb 2 (workEight n) / scale n) atTop (nhds (√8)) := by
  simpa only [optimum_sqrt_eight.value] using
    twoCosts_ratio (B := YEight) (d := dEight) (u := fun _ => 2)
      (v := fun _ => 1) (w := fun _ => 0) tuning_eight
      (Eventually.of_forall YEight_pos) grouped_limit_eight
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

theorem totalEight_limit (C : ℝ) :
    Tendsto (fun n => logb 2 (totalEight C n) / scale n) atTop (nhds (√8)) := by
  have h := (sqrt_over_scale.const_mul C).add workEight_limit
  rw [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hp : 0 < workEight n := by unfold workEight twoCosts YEight BEight; positivity
  have he (b : ℝ) : logb 2 ((2 : ℝ) ^ b) = b := by
    rw [← log_div_log, log_rpow (by norm_num), mul_div_cancel_right₀ _ (by positivity)]
  rw [totalEight, logb_mul (by positivity) hp.ne', he]
  ring

theorem sqrt_eight_lt_sqrt_twelve : √(8 : ℝ) < √(12 : ℝ) :=
  Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem two_lt_sqrt_eight : (2 : ℝ) < √(8 : ℝ) := by
  rw [show (2 : ℝ) = √(4 : ℝ) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem upper_bound_eight {time : ℕ → ℕ} {C ε : ℝ}
    (hcost : ∀ᶠ q in atTop, (time q : ℝ) ≤ totalEight C (bits q)) (hε : 0 < ε) :
    ∀ᶠ q in atTop, (time q : ℝ) ≤ exp ((√8 + ε) * lScale q) :=
  transfer (totalEight_limit C) hcost hε

/-- Exact `L[1/2, √8]` clock dominating any runtime `time q`. -/
def clockEight (time : ℕ → ℕ) (q : ℕ) : ℕ :=
  max (time q) ⌈exp (√8 * lScale q)⌉₊

private theorem lScale_atTop : Tendsto lScale atTop atTop := by
  have hx : Tendsto (fun q : ℕ => log q) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_sqrt_atTop.comp (hx.atTop_mul_atTop₀ (tendsto_log_atTop.comp hx))

theorem clockEight_upper {time : ℕ → ℕ} {C : ℝ}
    (hcost : ∀ᶠ q in atTop, (time q : ℝ) ≤ totalEight C (bits q))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ q in atTop, (clockEight time q : ℝ) ≤ exp ((√8 + ε) * lScale q) := by
  have ht := upper_bound_eight hcost hε
  have hlarge := (lScale_atTop.const_mul_atTop hε).eventually (eventually_ge_atTop (log 2))
  filter_upwards [ht, hlarge] with q hq he
  rw [clockEight, Nat.cast_max]
  refine max_le hq ?_
  have hs : 0 ≤ lScale q := sqrt_nonneg _
  have h1 : 1 ≤ exp (√8 * lScale q) := Real.one_le_exp (by positivity)
  have h2 : 2 ≤ exp (ε * lScale q) := (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mp he
  rw [add_mul, exp_add]
  refine (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_
  exact (show exp (√8 * lScale q) + 1 ≤ exp (√8 * lScale q) * 2 by linarith only [h1]).trans
    (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)

private theorem rate_eight_of_bounds {t : ℕ → ℕ}
    (hlo : ∀ᶠ q in atTop, exp (√8 * lScale q) ≤ (t q : ℝ))
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, (t q : ℝ) ≤ exp ((√8 + ε) * lScale q)) :
    ECSolve.Specification.rate t (√8) := by
  have hscale : ∀ᶠ q in atTop, 0 < lScale q :=
    lScale_atTop.eventually (eventually_gt_atTop 0)
  refine ⟨tendsto_order.mpr ⟨?_, ?_⟩, hup⟩
  · intro z hz
    filter_upwards [hscale, hlo] with q hq hl
    have hp : (0 : ℝ) < t q := (exp_pos _).trans_le hl
    exact hz.trans_le ((le_div_iff₀ hq).mpr ((le_log_iff_exp_le hp).mpr hl))
  · intro z hz
    have he : 0 < (z - √8) / 2 := by linarith only [hz]
    filter_upwards [hscale, hlo, hup _ he] with q hq hl hc
    have hp : (0 : ℝ) < t q := (exp_pos _).trans_le hl
    exact ((div_le_iff₀ hq).mpr ((log_le_iff_le_exp hp).mpr hc)).trans_lt (by linarith only [hz])

/-- Bridge to `ECSolve.Specification.rate`: any runtime eventually bounded by
`totalEight C (bits q)` is dominated by `clockEight time` achieving `L[1/2, √8]`. -/
theorem rate_sqrt_eight_of_overhead_work {time : ℕ → ℕ} {C : ℝ}
    (hcost : ∀ᶠ q in atTop, (time q : ℝ) ≤ totalEight C (bits q)) :
    (∀ q, time q ≤ clockEight time q) ∧ ECSolve.Specification.rate (clockEight time) (√8) := by
  refine ⟨fun _ => le_max_left _ _, rate_eight_of_bounds ?_ (clockEight_upper hcost)⟩
  refine Eventually.of_forall fun q => ?_
  rw [clockEight, Nat.cast_max]
  exact (Nat.le_ceil _).trans (le_max_right _ _)

/-- Specialization of `rate_sqrt_eight_of_overhead_work` to `2^(C √n) * Y^2 * n^d`. -/
theorem rate_sqrt_eight_of_nodeTime {time : ℕ → ℕ} {C : ℝ}
    (hcost : ∀ᶠ q in atTop, (time q : ℝ) ≤ overheadEight C (bits q) * nodeTimeEight (bits q)) :
    (∀ q, time q ≤ clockEight time q) ∧ ECSolve.Specification.rate (clockEight time) (√8) := by
  apply rate_sqrt_eight_of_overhead_work (C := C)
  filter_upwards [hcost] with q hq
  exact hq.trans
    (mul_le_mul_of_nonneg_left (nodeTimeEight_le_workEight _) (by unfold overheadEight; positivity))

end

end LHalf2Compact.RateSqrtEight1D
