import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Unconditional Rate Lock-In & Single-Sum Splitting No-Go Barriers

Formalizes four unconditional barriers for compact `L[1/2]` / `L[1/3]` designs:
1. `one_dim_covering_lb` & `one_dim_covering_lb_of_weight_sum`:
   Unconditional `Ω(d * B^2)` covering-radius lower bound for 1D `ℤ^d (mod B)`.
2. `quotient_remainder_half_lb` & `geom_telescoping_slope_pos`:
   Unconditional `α ≥ 1/2` quotient-remainder trade-off and positive telescoping slope.
3. `master_rate_amgm` & `weight_index_cancellation`:
   Exact AM-GM master rate lower bound `2 * √(κ * α) ≤ κ / x + α * x` and weight-index
   cancellation `(k / 2) * (B^2 / (2 * k)) = B^2 / 4`.
4. `single_sum_no_go`:
   Exact `det(G) = ℓ^2` prime-square single-sum splitting classification no-go theorem.
-/

namespace LHalf2CompactV2.RateLockInBarriers

/-! ### 1. Unconditional `Ω(d B^2)` Covering-Radius Bound for 1D `ℤ` -/

lemma half_le_natAbs_of_zmod_eq {B : ℕ} (hB : 2 ≤ B) {x : ℤ}
    (hx : (x : ZMod B) = ((B / 2 : ℕ) : ZMod B)) :
    B / 2 ≤ x.natAbs := by
  have hdvd : (B : ℤ) ∣ x - ((B / 2 : ℕ) : ℤ) := by
    have h0 : ((x - ((B / 2 : ℕ) : ℤ) : ℤ) : ZMod B) = 0 := by
      simp only [Int.cast_sub, Int.cast_natCast]
      exact sub_eq_zero.mpr hx
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ B).mp h0
  rcases hdvd with ⟨q, hq⟩
  have h2 : 2 * ((B / 2 : ℕ) : ℤ) ≤ (B : ℤ) := by omega
  by_cases hq0 : 0 ≤ q
  · have hxge : ((B / 2 : ℕ) : ℤ) ≤ x := by nlinarith
    omega
  · have hqle : q ≤ -1 := by omega
    have hxle : x ≤ -((B / 2 : ℕ) : ℤ) := by nlinarith
    omega

theorem one_dim_covering_lb {B d H : ℕ} (hB : 2 ≤ B)
    (hcov : ∀ z : Fin d → ZMod B, ∃ x : Fin d → ℤ,
      (∀ i, (x i : ZMod B) = z i) ∧ ∑ i, (x i).natAbs ^ 2 ≤ H) :
    d * (B / 2) ^ 2 ≤ H := by
  obtain ⟨x, hx_res, hx_norm⟩ := hcov (fun _ => ((B / 2 : ℕ) : ZMod B))
  have hterm : ∀ i : Fin d, (B / 2) ^ 2 ≤ (x i).natAbs ^ 2 := fun i =>
    Nat.pow_le_pow_left (half_le_natAbs_of_zmod_eq hB (hx_res i)) 2
  have hsum : d * (B / 2) ^ 2 ≤ ∑ i : Fin d, (x i).natAbs ^ 2 := by
    calc d * (B / 2) ^ 2 = ∑ _i : Fin d, (B / 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin d, (x i).natAbs ^ 2 := Finset.sum_le_sum fun i _ => hterm i
  exact hsum.trans hx_norm

theorem one_dim_covering_lb_of_weight_sum {B d H : ℕ} (hB : 2 ≤ B)
    (c : ℕ → ℚ) (hsupp : ∀ k, H < k → c k = 0)
    (box : Finset (Fin d → ℤ))
    (hsum : ∀ z : Fin d → ZMod B,
      ∑ x ∈ box.filter (fun x => ∀ i, (x i : ZMod B) = z i),
        c (∑ i, (x i).natAbs ^ 2) = 1) :
    d * (B / 2) ^ 2 ≤ H := by
  apply one_dim_covering_lb hB
  intro z
  have hne : ∑ x ∈ box.filter (fun x => ∀ i, (x i : ZMod B) = z i),
      c (∑ i, (x i).natAbs ^ 2) ≠ 0 := by
    rw [hsum z]; exact one_ne_zero
  obtain ⟨x, hx_mem, hx_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.mem_filter] at hx_mem
  refine ⟨x, hx_mem.2, ?_⟩
  by_contra hgt
  exact hx_nz (hsupp _ (Nat.lt_of_not_ge hgt))

/-! ### 2. Unconditional `α ≥ 1/2` Quotient-Remainder & Telescoping Slope Barriers -/

theorem quotient_remainder_half_lb {W T : ℝ} (hW : 0 < W) (hT : 0 < T) :
    Real.sqrt W / 2 ≤ max (W / (2 * T)) (T / 2) := by
  rcases le_or_gt T (Real.sqrt W) with hle | hgt
  · refine le_trans ?_ (le_max_left _ _)
    have hmul : Real.sqrt W * T ≤ W := by
      calc Real.sqrt W * T ≤ Real.sqrt W * Real.sqrt W :=
            mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg W)
        _ = W := Real.mul_self_sqrt hW.le
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
    linarith
  · exact le_trans (by linarith) (le_max_right _ _)

theorem geom_telescoping_slope_pos {ρ : ℝ} (hlo : (1 / 2 : ℝ) ≤ ρ) (hhi : ρ < 1) :
    1 < Real.logb 2 3 / Real.logb 2 (1 / ρ) := by
  have hρpos : 0 < ρ := by linarith
  have h1lt : 1 < 1 / ρ := (one_lt_div hρpos).mpr hhi
  have hle2 : 1 / ρ ≤ 2 := (div_le_iff₀ hρpos).mpr (by linarith)
  have hlogpos : 0 < Real.logb 2 (1 / ρ) :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) h1lt
  have hloglt : Real.logb 2 (1 / ρ) < Real.logb 2 3 :=
    Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by linarith)
  exact (one_lt_div hlogpos).mpr hloglt

/-! ### 3. AM-GM Master Rate Bound & Weight-Index Cancellation -/

theorem master_rate_amgm {κ α x : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hx : 0 < x) :
    2 * Real.sqrt (κ * α) ≤ κ / x + α * x := by
  have hsq : 0 ≤ (Real.sqrt κ - Real.sqrt α * x) ^ 2 := sq_nonneg _
  have hκs : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have hαs : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have hprod : Real.sqrt (κ * α) = Real.sqrt κ * Real.sqrt α := Real.sqrt_mul hκ.le α
  have hmul : 2 * Real.sqrt (κ * α) * x ≤ κ + α * x ^ 2 := by
    rw [hprod]
    nlinarith [hsq, hκs, hαs]
  have hdiv : κ / x + α * x = (κ + α * x ^ 2) / x := by field_simp
  rw [hdiv, le_div_iff₀ hx]
  exact hmul

theorem master_rate_amgm_eq {κ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) :
    κ / Real.sqrt (κ / α) + α * Real.sqrt (κ / α) = 2 * Real.sqrt (κ * α) := by
  have hspos : 0 < Real.sqrt (κ / α) := Real.sqrt_pos.mpr (div_pos hκ hα)
  have hsne : Real.sqrt (κ / α) ≠ 0 := hspos.ne'
  have hαne : α ≠ 0 := hα.ne'
  apply mul_right_cancel₀ hsne
  have h1 : (κ / Real.sqrt (κ / α) + α * Real.sqrt (κ / α)) * Real.sqrt (κ / α) = 2 * κ := by
    calc (κ / Real.sqrt (κ / α) + α * Real.sqrt (κ / α)) * Real.sqrt (κ / α)
        = κ + α * (Real.sqrt (κ / α) * Real.sqrt (κ / α)) := by field_simp
      _ = κ + α * (κ / α) := by rw [Real.mul_self_sqrt (div_pos hκ hα).le]
      _ = 2 * κ := by field_simp; ring
  have h2 : 2 * Real.sqrt (κ * α) * Real.sqrt (κ / α) = 2 * κ := by
    rw [mul_assoc, ← Real.sqrt_mul (mul_pos hκ hα).le]
    have hEq : κ * α * (κ / α) = κ ^ 2 := by field_simp
    rw [hEq, Real.sqrt_sq hκ.le]
  rw [h1, h2]

theorem master_rate_concrete_two :
    2 * Real.sqrt ((2 : ℝ) * (1 / 2)) = 2 := by
  norm_num

theorem master_rate_concrete_sqrt_two :
    2 * Real.sqrt ((1 : ℝ) * (1 / 2)) = Real.sqrt 2 := by
  calc 2 * Real.sqrt ((1 : ℝ) * (1 / 2))
      = Real.sqrt (2 ^ 2) * Real.sqrt (1 / 2) := by
        rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), one_mul]
    _ = Real.sqrt (2 ^ 2 * (1 / 2)) := by rw [← Real.sqrt_mul (by norm_num)]
    _ = Real.sqrt 2 := by norm_num

theorem weight_index_cancellation {k B : ℝ} (hk : k ≠ 0) :
    (k / 2) * (B ^ 2 / (2 * k)) = B ^ 2 / 4 := by
  field_simp
  ring

/-! ### 4. Exact `det(G) = ℓ^2` Single-Sum Splitting No-Go Theorem -/

lemma exists_dvd_of_prime_dvd_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ}
    {p : ℕ} (hp : Nat.Prime p) (hd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp at hd; exact absurd hd hp.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · obtain ⟨i, hi, hid⟩ := ih h
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

theorem single_sum_no_go {ℓ k : ℕ} (hℓ : Nat.Prime ℓ) (m : Fin k → ℕ)
    (hprod : ∏ i, m i = ℓ ^ 2) :
    (∃ i, m i = ℓ ^ 2 ∧ ∀ j, j ≠ i → m j = 1) ∨
      (∃ i j, i ≠ j ∧ m i = ℓ ∧ m j = ℓ ∧ ∀ t, t ≠ i → t ≠ j → m t = 1) := by
  have hℓdvd : ℓ ∣ ∏ i, m i := by rw [hprod]; exact dvd_pow_self ℓ two_ne_zero
  obtain ⟨i, -, hi_dvd⟩ := exists_dvd_of_prime_dvd_prod hℓ hℓdvd
  have hi_dvd_sq : m i ∣ ℓ ^ 2 := by
    rw [← hprod]; exact Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  obtain ⟨r, hr_le, hmi⟩ := (Nat.dvd_prime_pow hℓ).mp hi_dvd_sq
  have hr_ne0 : r ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hmi
    exact hℓ.ne_one (Nat.dvd_one.mp (hmi ▸ hi_dvd))
  have hsplit1 : m i * ∏ j ∈ Finset.univ.erase i, m j = ℓ ^ 2 := by
    rw [Finset.mul_prod_erase Finset.univ m (Finset.mem_univ i), hprod]
  have hr_cases : r = 1 ∨ r = 2 := by omega
  rcases hr_cases with rfl | rfl
  · right
    rw [pow_one] at hmi
    have hrem : ∏ j ∈ Finset.univ.erase i, m j = ℓ := by
      have hmul : ℓ * ∏ j ∈ Finset.univ.erase i, m j = ℓ * ℓ := by
        simpa [hmi, sq] using hsplit1
      exact Nat.eq_of_mul_eq_mul_left hℓ.pos hmul
    have hℓdvd2 : ℓ ∣ ∏ j ∈ Finset.univ.erase i, m j := by rw [hrem]
    obtain ⟨j, hj_mem, hj_dvd⟩ := exists_dvd_of_prime_dvd_prod hℓ hℓdvd2
    have hji : j ≠ i := (Finset.mem_erase.mp hj_mem).1
    have hj_dvd_ℓ : m j ∣ ℓ := by rw [← hrem]; exact Finset.dvd_prod_of_mem m hj_mem
    have hmj : m j = ℓ := Nat.dvd_antisymm hj_dvd_ℓ hj_dvd
    have hsplit2 : m j * ∏ t ∈ (Finset.univ.erase i).erase j, m t = ℓ := by
      rw [Finset.mul_prod_erase _ m hj_mem, hrem]
    have hrem2 : ∏ t ∈ (Finset.univ.erase i).erase j, m t = 1 := by
      have hmul : ℓ * ∏ t ∈ (Finset.univ.erase i).erase j, m t = ℓ * 1 := by
        simpa [hmj] using hsplit2
      exact Nat.eq_of_mul_eq_mul_left hℓ.pos hmul
    refine ⟨i, j, hji.symm, hmi, hmj, fun t hti htj => ?_⟩
    exact (Finset.prod_eq_one_iff.mp hrem2) t
      (Finset.mem_erase.mpr ⟨htj, Finset.mem_erase.mpr ⟨hti, Finset.mem_univ t⟩⟩)
  · left
    have hrem : ∏ j ∈ Finset.univ.erase i, m j = 1 := by
      have hmul : ℓ ^ 2 * ∏ j ∈ Finset.univ.erase i, m j = ℓ ^ 2 * 1 := by
        simpa [hmi] using hsplit1
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hℓ.pos 2) hmul
    refine ⟨i, hmi, fun j hji => ?_⟩
    exact (Finset.prod_eq_one_iff.mp hrem) j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)

end LHalf2CompactV2.RateLockInBarriers
