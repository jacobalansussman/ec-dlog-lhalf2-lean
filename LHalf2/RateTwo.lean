import ECIdentity.Rate
import ECSolve.Specification

/-!
# Kiltz Section 2 Parameters and the `L[1/2, 2]` Asymptotic Rate
Eq. (2.1) digit parameters and the asymptotic `L[1/2, 2]` rate bridge to `ECSolve.Specification.rate`.
-/

namespace LHalf2.RateTwo

open ECIdentity.Rate Filter Real

noncomputable section

def dTwo (n : ℕ) : ℕ := ⌈(2 : ℝ) * raw n⌉₊
def aTwo (n : ℕ) : ℕ := smallDim n
def gTwo (n : ℕ) : ℕ := ⌈(aTwo n : ℝ) / dTwo n⌉₊
def kTwo (n : ℕ) : ℕ := ⌈(n : ℝ) / (2 * aTwo n)⌉₊
def ATwo (n : ℕ) : ℕ := 2 ^ kTwo n
def BTwo (n : ℕ) : ℕ := ATwo n ^ 2 + 1
def YTwo (n : ℕ) : ℕ := BTwo n ^ gTwo n
def workTwo (n : ℕ) : ℝ := twoCosts (YTwo n) (dTwo n) n 2 (1 / 2) 0
def nodeTimeTwo (n : ℕ) : ℝ := (YTwo n : ℝ) ^ 2 * (n : ℝ) ^ ((dTwo n : ℝ) / 2)
def overheadTwo (C : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ (C * √(n : ℝ))
def totalTwo (C : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ (C * √(n : ℝ)) * workTwo n

theorem dimension_two (n : ℕ) :
    dTwo n = ⌈√(4 * (n : ℝ) / Nat.clog 2 n)⌉₊ := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [dTwo, raw, mul_div_assoc, sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]

theorem tuning_two : Tuning dTwo 2 := ceiling_tuning (by norm_num : (0 : ℝ) < 2)

theorem aTwo_pos {n : ℕ} (hn : 1 < n) : 0 < (aTwo n : ℝ) :=
  (sqrt_pos_of_pos (by positivity : (0 : ℝ) < n)).trans_le (Nat.le_ceil _)

theorem kTwo_pos {n : ℕ} (hn : 1 < n) : 0 < kTwo n := by
  have ha := aTwo_pos hn
  exact Nat.ceil_pos.mpr (by positivity : 0 < (n : ℝ) / (2 * aTwo n))

theorem BTwo_odd {n : ℕ} (hn : 1 < n) : Odd (BTwo n) := by
  have hk : kTwo n ≠ 0 := (kTwo_pos hn).ne'
  have hA : Even (ATwo n) := (show Even (2 : ℕ) from ⟨1, rfl⟩).pow_of_ne_zero hk
  exact (hA.pow_of_ne_zero (by decide : 2 ≠ 0)).add_odd odd_one

theorem YTwo_pos (n : ℕ) : 0 < YTwo n := by
  unfold YTwo BTwo
  positivity

theorem YTwo_pow_dTwo_gt {n : ℕ} (hn : 1 < n) : 2 ^ n < YTwo n ^ dTwo n := by
  have ha := aTwo_pos hn
  have hd := tuning_two.dim_pos hn
  have hka : n ≤ 2 * kTwo n * aTwo n := by
    have h : (n : ℝ) ≤ (kTwo n : ℝ) * (2 * aTwo n) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * aTwo n)).mp (Nat.le_ceil _)
    have h' : (n : ℝ) ≤ ((2 * kTwo n * aTwo n : ℕ) : ℝ) := by push_cast; linarith only [h]
    exact_mod_cast h'
  have hgd : aTwo n ≤ gTwo n * dTwo n := by
    have h : (aTwo n : ℝ) ≤ (gTwo n : ℝ) * dTwo n :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < dTwo n)).mp (Nat.le_ceil _)
    exact_mod_cast h
  have hha : 0 < aTwo n := by exact_mod_cast ha
  calc
    2 ^ n ≤ 2 ^ (2 * kTwo n * aTwo n) := Nat.pow_le_pow_right (by decide) hka
    _ = (ATwo n ^ 2) ^ aTwo n := by
      rw [ATwo, ← pow_mul, ← pow_mul]
      congr 1
      ring
    _ < BTwo n ^ aTwo n := Nat.pow_lt_pow_left (Nat.lt_succ_self _) hha.ne'
    _ ≤ BTwo n ^ (gTwo n * dTwo n) := Nat.pow_le_pow_right (by unfold BTwo; omega) hgd
    _ = YTwo n ^ dTwo n := by rw [YTwo, pow_mul]

theorem small_bounds_two {n : ℕ} (hn : 1 < n) :
    (n : ℝ) / aTwo n ≤ logb 2 (BTwo n) ∧ logb 2 (BTwo n) ≤ (n : ℝ) / aTwo n + 3 := by
  have ha := aTwo_pos hn
  have e : 2 * ((n : ℝ) / (2 * aTwo n)) = (n : ℝ) / aTwo n := by field_simp
  have hlo : (n : ℝ) / aTwo n ≤ 2 * kTwo n := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  have hhi : (kTwo n : ℝ) < (n : ℝ) / (2 * aTwo n) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h0 : 0 < (ATwo n : ℝ) ^ 2 := by unfold ATwo; positivity
  have h1 : (1 : ℝ) ≤ (ATwo n : ℝ) ^ 2 := by
    exact_mod_cast (show 1 ≤ ATwo n ^ 2 from Nat.one_le_pow _ _ (by unfold ATwo; positivity))
  have hlog : logb 2 ((ATwo n : ℝ) ^ 2) = 2 * kTwo n := by
    simp only [ATwo, Nat.cast_pow, Nat.cast_ofNat, logb_pow, log₂_two, mul_one]
  rw [BTwo, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  constructor
  · rw [← hlog] at hlo
    exact hlo.trans (logb_le_logb_of_le (by norm_num) h0 (by linarith only []))
  · have hc := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (show (ATwo n : ℝ) ^ 2 + 1 ≤ 2 * (ATwo n : ℝ) ^ 2 by linarith only [h1])
    rw [logb_mul (by norm_num) h0.ne', log₂_two, hlog] at hc
    linarith only [hc, hhi, e]

theorem grouped_bounds_two {n : ℕ} (hn : 1 < n) :
    (n : ℝ) / dTwo n ≤ logb 2 (YTwo n) ∧
    logb 2 (YTwo n) ≤ (n : ℝ) / dTwo n + 4 * √(n : ℝ) + 6 := by
  have ha : √(n : ℝ) ≤ (aTwo n : ℝ) := Nat.le_ceil _
  have ha' : (aTwo n : ℝ) < √(n : ℝ) + 1 := Nat.ceil_lt_add_one (sqrt_nonneg _)
  have hap := aTwo_pos hn
  have hd := tuning_two.dim_pos hn
  have hratio : (n : ℝ) / aTwo n ≤ √(n : ℝ) := by
    apply (div_le_iff₀ hap).mpr
    exact (mul_self_sqrt (by positivity : 0 ≤ (n : ℝ))).symm.le.trans
      (mul_le_mul_of_nonneg_left ha (sqrt_nonneg _))
  have hAr : (aTwo n : ℝ) / dTwo n ≤ aTwo n := div_le_self hap.le (by exact_mod_cast hd)
  have hprod : (aTwo n : ℝ) / dTwo n * ((n : ℝ) / aTwo n) = (n : ℝ) / dTwo n := by field_simp
  obtain ⟨hlo, hhi⟩ := small_bounds_two hn
  rw [YTwo, Nat.cast_pow, logb_pow]
  constructor
  · rw [← hprod]
    exact mul_le_mul (Nat.le_ceil _) hlo (by positivity) (by positivity)
  · calc
      _ ≤ ((aTwo n : ℝ) / dTwo n + 1) * ((n : ℝ) / aTwo n + 3) :=
        mul_le_mul (Nat.ceil_lt_add_one (by positivity : 0 ≤ (aTwo n : ℝ) / dTwo n)).le
          hhi ((show 0 ≤ (n : ℝ) / aTwo n by positivity).trans hlo) (by positivity)
      _ = (n : ℝ) / dTwo n + (n : ℝ) / aTwo n + 3 * ((aTwo n : ℝ) / dTwo n) + 3 := by
        rw [← hprod]
        ring
      _ ≤ _ := by linarith only [hratio, hAr, ha']

theorem grouped_limit_two :
    Tendsto (fun n => logb 2 (YTwo n) / scale n) atTop (nhds (2 : ℝ)⁻¹) := by
  have hhi := (tuning_two.quotient_ratio.add (sqrt_over_scale.const_mul 4)).add
    (scale_atTop.const_div_atTop 6)
  rw [mul_zero, add_zero, add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tuning_two.quotient_ratio hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (grouped_bounds_two hn).1 (sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    rw [← mul_div_assoc, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (grouped_bounds_two hn).2 (sqrt_nonneg _)

theorem optimum_two : Optimal (profile 2 (1 / 2) 0) 2 2 :=
  profile_optimal (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem workTwo_eq_nodeTimeTwo_add_one (n : ℕ) :
    workTwo n = nodeTimeTwo n + 1 := by
  have h2 (z : ℝ) : z ^ (2 : ℝ) = z ^ 2 := by exact_mod_cast Real.rpow_natCast z 2
  unfold workTwo twoCosts nodeTimeTwo
  rw [h2, Real.rpow_zero, show (1 : ℝ) / 2 * (dTwo n : ℝ) = (dTwo n : ℝ) / 2 by ring]

theorem nodeTimeTwo_le_workTwo (n : ℕ) : nodeTimeTwo n ≤ workTwo n := by
  rw [workTwo_eq_nodeTimeTwo_add_one]
  linarith only []

theorem workTwo_limit :
    Tendsto (fun n => logb 2 (workTwo n) / scale n) atTop (nhds 2) := by
  simpa only [optimum_two.value] using
    twoCosts_ratio (B := YTwo) (d := dTwo) (u := fun _ => 2)
      (v := fun _ => 1 / 2) (w := fun _ => 0) tuning_two
      (Eventually.of_forall YTwo_pos) grouped_limit_two
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

theorem totalTwo_limit (C : ℝ) :
    Tendsto (fun n => logb 2 (totalTwo C n) / scale n) atTop (nhds 2) := by
  have h := (sqrt_over_scale.const_mul C).add workTwo_limit
  rw [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hp : 0 < workTwo n := by unfold workTwo twoCosts YTwo BTwo; positivity
  have he (b : ℝ) : logb 2 ((2 : ℝ) ^ b) = b := by
    rw [← log_div_log, log_rpow (by norm_num), mul_div_cancel_right₀ _ (by positivity)]
  rw [totalTwo, logb_mul (by positivity) hp.ne', he]
  ring

theorem field_limit_two (C : ℝ) :
    Tendsto (fun q => log (totalTwo C (bits q)) / lScale q) atTop (nhds 2) :=
  log_field_ratio (totalTwo_limit C)

theorem upper_bound_two {time : ℕ → ℕ} {C ε : ℝ}
    (hcost : ∀ᶠ q in atTop, (time q : ℝ) ≤ totalTwo C (bits q))
    (hε : 0 < ε) :
    ∀ᶠ q in atTop, (time q : ℝ) ≤ exp ((2 + ε) * lScale q) :=
  transfer (totalTwo_limit C) hcost hε

/-- Exact `L[1/2, 2]` clock dominating any runtime `time q`. -/
def clockTwo (time : ℕ → ℕ) (q : ℕ) : ℕ :=
  max (time q) ⌈exp (2 * lScale q)⌉₊

private theorem lScale_atTop : Tendsto lScale atTop atTop := by
  have hx : Tendsto (fun q : ℕ => log q) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_sqrt_atTop.comp (hx.atTop_mul_atTop₀ (tendsto_log_atTop.comp hx))

theorem clockTwo_upper {time : ℕ → ℕ} {C : ℝ}
    (hcost : ∀ᶠ q in atTop, (time q : ℝ) ≤ totalTwo C (bits q))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ q in atTop, (clockTwo time q : ℝ) ≤ exp ((2 + ε) * lScale q) := by
  have ht := upper_bound_two hcost hε
  have hlarge := (lScale_atTop.const_mul_atTop hε).eventually (eventually_ge_atTop (log 2))
  filter_upwards [ht, hlarge] with q hq he
  rw [clockTwo, Nat.cast_max]
  refine max_le hq ?_
  have hs : 0 ≤ lScale q := sqrt_nonneg _
  have h1 : 1 ≤ exp (2 * lScale q) := Real.one_le_exp (by positivity)
  have h2 : 2 ≤ exp (ε * lScale q) := (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mp he
  rw [add_mul, exp_add]
  refine (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_
  exact (show exp (2 * lScale q) + 1 ≤ exp (2 * lScale q) * 2 by linarith only [h1]).trans
    (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)

private theorem rate_two_of_bounds {t : ℕ → ℕ}
    (hlo : ∀ᶠ q in atTop, exp (2 * lScale q) ≤ (t q : ℝ))
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, (t q : ℝ) ≤ exp ((2 + ε) * lScale q)) :
    ECSolve.Specification.rate t 2 := by
  have hscale : ∀ᶠ q in atTop, 0 < lScale q :=
    lScale_atTop.eventually (eventually_gt_atTop 0)
  refine ⟨tendsto_order.mpr ⟨?_, ?_⟩, hup⟩
  · intro z hz
    filter_upwards [hscale, hlo] with q hq hl
    have hp : (0 : ℝ) < t q := (exp_pos _).trans_le hl
    exact hz.trans_le ((le_div_iff₀ hq).mpr ((le_log_iff_exp_le hp).mpr hl))
  · intro z hz
    have he : 0 < (z - 2) / 2 := by linarith only [hz]
    filter_upwards [hscale, hlo, hup _ he] with q hq hl hc
    have hp : (0 : ℝ) < t q := (exp_pos _).trans_le hl
    exact ((div_le_iff₀ hq).mpr ((log_le_iff_le_exp hp).mpr hc)).trans_lt (by linarith only [hz])

/-- Any function `t` sandwiched between `exp (2 * lScale q)` and `totalTwo C (bits q)`
satisfies `ECSolve.Specification.rate t 2`. -/
theorem rate_two_of_two_sided {t : ℕ → ℕ} {C : ℝ}
    (hlo : ∀ᶠ q in atTop, exp (2 * lScale q) ≤ (t q : ℝ))
    (hhi : ∀ᶠ q in atTop, (t q : ℝ) ≤ totalTwo C (bits q)) :
    ECSolve.Specification.rate t 2 :=
  rate_two_of_bounds hlo fun _ hε => upper_bound_two hhi hε

/-- Bridge to `ECSolve.Specification.rate`: any runtime eventually bounded by
`totalTwo C (bits q)` is dominated by `clockTwo time` which achieves `L[1/2, 2]`. -/
theorem rate_two_of_overhead_work {time : ℕ → ℕ} {C : ℝ}
    (hcost : ∀ᶠ q in atTop, (time q : ℝ) ≤ totalTwo C (bits q)) :
    (∀ q, time q ≤ clockTwo time q) ∧ ECSolve.Specification.rate (clockTwo time) 2 := by
  refine ⟨fun _ => le_max_left _ _, rate_two_of_bounds ?_ (clockTwo_upper hcost)⟩
  refine Eventually.of_forall fun q => ?_
  rw [clockTwo, Nat.cast_max]
  exact (Nat.le_ceil _).trans (le_max_right _ _)

/-- Specialization of `rate_two_of_overhead_work` to `2^(C √n) * Y^2 * n^(d/2)`. -/
theorem rate_two_of_nodeTime {time : ℕ → ℕ} {C : ℝ}
    (hcost : ∀ᶠ q in atTop, (time q : ℝ) ≤ overheadTwo C (bits q) * nodeTimeTwo (bits q)) :
    (∀ q, time q ≤ clockTwo time q) ∧ ECSolve.Specification.rate (clockTwo time) 2 := by
  apply rate_two_of_overhead_work (C := C)
  filter_upwards [hcost] with q hq
  exact hq.trans (mul_le_mul_of_nonneg_left (nodeTimeTwo_le_workTwo _) (by unfold overheadTwo; positivity))

end

end LHalf2.RateTwo
