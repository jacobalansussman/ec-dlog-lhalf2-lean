import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Direct `𝔽_p` Plane-Sum Discrete-Jump Recovery Identity

Formalizes the pure `𝔽_p` 1D plane-sum discrete-jump recovery identity (Track 4):
1. `planePoleCoeff ℓ x a`: weighted count `∑_{j, k < ℓ, j + kx ≡ a (mod ℓ)} j · k`.
2. `planePoleCoeff_jump_div` and `planePoleCoeff_jump_exact`: exact jump identity
   `planePoleCoeff ℓ x 1 - planePoleCoeff ℓ x 0 = ℓ(ℓ - 1)/2 - ℓ · y`
   for `x · y ≡ 1 (mod ℓ)`.
3. `planePoleCoeff_jump_zmod` and `planePoleCoeff_recover_y_zmod`: direct reduction and
   recovery of `y = x⁻¹ mod ℓ` inside any prime field `ZMod p` with `(ℓ : ZMod p) ≠ 0`.
4. `bilinear_weight_baseB_separable`: base-`B` separability of bilinear digit weights.
-/

namespace LHalf2CompactV2.DirectPlaneFp

open scoped BigOperators

/-- Bilinear plane pole coefficient `∑_{0 ≤ j, k < ℓ, j + k x ≡ a (mod ℓ)} j · k`. -/
def planePoleCoeff (ℓ x a : ℕ) : ℤ :=
  ∑ j ∈ Finset.range ℓ, ∑ k ∈ Finset.range ℓ,
    if (j + k * x) % ℓ = a then (j : ℤ) * (k : ℤ) else 0

/-- Unique `j ∈ [0, ℓ)` satisfying `(j + k * x) % ℓ = a` (for `a < ℓ`). -/
def uniqueJ (ℓ x a k : ℕ) : ℕ :=
  (ℓ + a - (k * x) % ℓ) % ℓ

private lemma uniqueJ_lt {ℓ x a k : ℕ} (hℓ : 0 < ℓ) : uniqueJ ℓ x a k < ℓ :=
  Nat.mod_lt _ hℓ

private lemma uniqueJ_spec {ℓ x a k : ℕ} (hℓ : 0 < ℓ) (ha : a < ℓ) :
    (uniqueJ ℓ x a k + k * x) % ℓ = a := by
  have hr : (k * x) % ℓ < ℓ := Nat.mod_lt _ hℓ
  unfold uniqueJ
  calc ((ℓ + a - k * x % ℓ) % ℓ + k * x) % ℓ
      = (ℓ + a - k * x % ℓ + k * x) % ℓ := Nat.mod_add_mod _ _ _
    _ = (ℓ + a - k * x % ℓ + k * x % ℓ) % ℓ := (Nat.add_mod_mod _ _ _).symm
    _ = (ℓ + a) % ℓ := by rw [Nat.sub_add_cancel (by omega)]
    _ = a := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt ha]

private lemma uniqueJ_eq_of_mod {ℓ x a j k : ℕ} (hℓ : 0 < ℓ) (hj : j < ℓ)
    (h : (j + k * x) % ℓ = a) : j = uniqueJ ℓ x a k := by
  have hr : (k * x) % ℓ < ℓ := Nat.mod_lt _ hℓ
  have hjr : (j + k * x % ℓ) % ℓ = a := (Nat.add_mod_mod j (k * x) ℓ).trans h
  unfold uniqueJ
  by_cases hlt : j + (k * x) % ℓ < ℓ
  · rw [Nat.mod_eq_of_lt hlt] at hjr
    have hsub : ℓ + a - (k * x) % ℓ = ℓ + j := by omega
    rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  · have hmod : (j + (k * x) % ℓ) % ℓ = j + (k * x) % ℓ - ℓ := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hjr
    have hsub : ℓ + a - (k * x) % ℓ = j := by omega
    rw [hsub, Nat.mod_eq_of_lt hj]

private lemma planePoleCoeff_eq_sum_uniqueJ {ℓ x a : ℕ} (hℓ : 0 < ℓ) (ha : a < ℓ) :
    planePoleCoeff ℓ x a = ∑ k ∈ Finset.range ℓ, (uniqueJ ℓ x a k : ℤ) * (k : ℤ) := by
  unfold planePoleCoeff
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hiff : ∀ j ∈ Finset.range ℓ,
      (if (j + k * x) % ℓ = a then (j : ℤ) * (k : ℤ) else 0) =
        if j = uniqueJ ℓ x a k then (j : ℤ) * (k : ℤ) else 0 := by
    intro j hj
    have hjlt : j < ℓ := Finset.mem_range.mp hj
    by_cases h1 : (j + k * x) % ℓ = a
    · have h2 : j = uniqueJ ℓ x a k := uniqueJ_eq_of_mod hℓ hjlt h1
      rw [if_pos h1, if_pos h2]
    · have h2 : j ≠ uniqueJ ℓ x a k := fun heq => h1 (heq ▸ uniqueJ_spec hℓ ha)
      rw [if_neg h1, if_neg h2]
  rw [Finset.sum_congr rfl hiff, Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr (uniqueJ_lt hℓ)]

private lemma uniqueJ_one_sub_zero {ℓ x k : ℕ} (hℓ : 2 ≤ ℓ) :
    (uniqueJ ℓ x 1 k : ℤ) - (uniqueJ ℓ x 0 k : ℤ) =
      1 - if (k * x) % ℓ = 1 then (ℓ : ℤ) else 0 := by
  have hℓ0 : 0 < ℓ := by omega
  have hr : (k * x) % ℓ < ℓ := Nat.mod_lt _ hℓ0
  unfold uniqueJ
  by_cases h0 : (k * x) % ℓ = 0
  · rw [h0]
    simp only [Nat.add_zero, Nat.sub_zero, Nat.mod_self]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
    have hne : (0 : ℕ) ≠ 1 := by omega
    simp [hne]
  · by_cases h1 : (k * x) % ℓ = 1
    · rw [h1]
      have hsub1 : ℓ + 1 - 1 = ℓ := by omega
      have hsub0 : ℓ + 0 - 1 = ℓ - 1 := by omega
      rw [hsub1, hsub0, Nat.mod_self, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]
      simp only [↓reduceIte, Nat.cast_zero]
      omega
    · have hgt : 1 < (k * x) % ℓ := by omega
      have hlt1 : ℓ + 1 - (k * x) % ℓ < ℓ := by omega
      have hlt0 : ℓ + 0 - (k * x) % ℓ < ℓ := by omega
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt0]
      simp only [h1, ↓reduceIte, sub_zero]
      omega

private lemma mul_mod_eq_one_iff {ℓ x y k : ℕ} (hy : y < ℓ) (hk : k < ℓ)
    (hxy : (x * y) % ℓ = 1) : (k * x) % ℓ = 1 ↔ k = y := by
  constructor
  · intro hkx
    have h1 : (k * x * y) % ℓ = y % ℓ := by
      rw [Nat.mul_mod, hkx, one_mul, Nat.mod_mod]
    have h2 : (k * (x * y)) % ℓ = k % ℓ := by
      rw [Nat.mul_mod, hxy, mul_one, Nat.mod_mod]
    rw [mul_assoc] at h1
    have hmod : k % ℓ = y % ℓ := h2.symm.trans h1
    rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hy] at hmod
  · rintro rfl
    rwa [mul_comm]

private lemma sum_range_nat (ℓ : ℕ) :
    (∑ k ∈ Finset.range ℓ, k) = ℓ * (ℓ - 1) / 2 := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]
    have hdvd : 2 ∣ n * (n - 1) := by
      obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n
      exact ⟨k, by omega⟩
    have h1 : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' hdvd
    have h2 : (n + 1) * n = n * (n - 1) + 2 * n := by
      cases n with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    omega

private lemma sum_range_int (ℓ : ℕ) :
    (∑ k ∈ Finset.range ℓ, (k : ℤ)) = ((ℓ * (ℓ - 1) / 2 : ℕ) : ℤ) := by
  rw [← Nat.cast_sum, sum_range_nat]

/-- **Discrete-jump recovery identity (divided form):**
For `ℓ ≥ 2` and modular inverses `x, y ∈ [1, ℓ)` with `x y ≡ 1 (mod ℓ)`,
`planePoleCoeff ℓ x 1 - planePoleCoeff ℓ x 0 = ℓ(ℓ - 1)/2 - ℓ · y`. -/
theorem planePoleCoeff_jump_div {ℓ x y : ℕ} (hℓ : 2 ≤ ℓ) (_hx1 : 1 ≤ x) (_hx : x < ℓ)
    (_hy1 : 1 ≤ y) (hy : y < ℓ) (hxy : (x * y) % ℓ = 1) :
    planePoleCoeff ℓ x 1 - planePoleCoeff ℓ x 0 =
      ((ℓ * (ℓ - 1) / 2 : ℕ) : ℤ) - (ℓ : ℤ) * (y : ℤ) := by
  have hℓ0 : 0 < ℓ := by omega
  rw [planePoleCoeff_eq_sum_uniqueJ hℓ0 (by omega : 1 < ℓ),
      planePoleCoeff_eq_sum_uniqueJ hℓ0 hℓ0, ← Finset.sum_sub_distrib]
  have hrew : ∀ k ∈ Finset.range ℓ,
      (uniqueJ ℓ x 1 k : ℤ) * (k : ℤ) - (uniqueJ ℓ x 0 k : ℤ) * (k : ℤ) =
        (k : ℤ) - if k = y then (ℓ : ℤ) * (k : ℤ) else 0 := by
    intro k hk
    have hklt : k < ℓ := Finset.mem_range.mp hk
    have hdiff := uniqueJ_one_sub_zero (x := x) (k := k) hℓ
    have hiff := mul_mod_eq_one_iff hy hklt hxy
    have hmul : (uniqueJ ℓ x 1 k : ℤ) * (k : ℤ) - (uniqueJ ℓ x 0 k : ℤ) * (k : ℤ) =
        ((uniqueJ ℓ x 1 k : ℤ) - (uniqueJ ℓ x 0 k : ℤ)) * (k : ℤ) := by ring
    rw [hmul, hdiff]
    by_cases hky : k = y
    · have hkx : (k * x) % ℓ = 1 := hiff.mpr hky
      rw [if_pos hkx, if_pos hky]; ring
    · have hkx : (k * x) % ℓ ≠ 1 := fun h => hky (hiff.mp h)
      rw [if_neg hkx, if_neg hky]; ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, sum_range_int, Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr hy]

/-- **Discrete-jump recovery identity (cleared-denominator form):**
`2 · (planePoleCoeff ℓ x 1 - planePoleCoeff ℓ x 0) = ℓ(ℓ - 1) - 2 ℓ y`. -/
theorem planePoleCoeff_jump_exact {ℓ x y : ℕ} (hℓ : 2 ≤ ℓ) (hx1 : 1 ≤ x) (hx : x < ℓ)
    (hy1 : 1 ≤ y) (hy : y < ℓ) (hxy : (x * y) % ℓ = 1) :
    2 * (planePoleCoeff ℓ x 1 - planePoleCoeff ℓ x 0) =
      (ℓ : ℤ) * (ℓ - 1 : ℤ) - 2 * (ℓ : ℤ) * (y : ℤ) := by
  rw [planePoleCoeff_jump_div hℓ hx1 hx hy1 hy hxy]
  have hdvd : 2 ∣ ℓ * (ℓ - 1) := by
    obtain ⟨k, hk⟩ := Nat.even_mul_pred_self ℓ
    exact ⟨k, by omega⟩
  have hnat : 2 * (ℓ * (ℓ - 1) / 2) = ℓ * (ℓ - 1) := Nat.mul_div_cancel' hdvd
  have hint : (2 : ℤ) * ((ℓ * (ℓ - 1) / 2 : ℕ) : ℤ) = (ℓ : ℤ) * (ℓ - 1 : ℤ) := by
    have hcast : ((2 * (ℓ * (ℓ - 1) / 2) : ℕ) : ℤ) = ((ℓ * (ℓ - 1) : ℕ) : ℤ) :=
      congrArg (Nat.cast : ℕ → ℤ) hnat
    have hsub : ((ℓ - 1 : ℕ) : ℤ) = (ℓ : ℤ) - 1 := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hsub] at hcast
    exact hcast
  linarith

/-- Reduction of the discrete-jump identity modulo any `p` (in `ZMod p`). -/
theorem planePoleCoeff_jump_zmod (p : ℕ) {ℓ x y : ℕ} (hℓ : 2 ≤ ℓ) (hx1 : 1 ≤ x) (hx : x < ℓ)
    (hy1 : 1 ≤ y) (hy : y < ℓ) (hxy : (x * y) % ℓ = 1) :
    ((planePoleCoeff ℓ x 1 - planePoleCoeff ℓ x 0 : ℤ) : ZMod p) =
      ((ℓ * (ℓ - 1) / 2 : ℕ) : ZMod p) - (ℓ : ZMod p) * (y : ZMod p) := by
  rw [planePoleCoeff_jump_div hℓ hx1 hx hy1 hy hxy]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]

/-- Direct closed-form recovery of `y = x⁻¹ mod ℓ` inside any prime field `ZMod p`
whenever `(ℓ : ZMod p) ≠ 0`. -/
theorem planePoleCoeff_recover_y_zmod (p : ℕ) [Fact p.Prime] {ℓ x y : ℕ}
    (hℓ : 2 ≤ ℓ) (hx1 : 1 ≤ x) (hx : x < ℓ) (hy1 : 1 ≤ y) (hy : y < ℓ)
    (hxy : (x * y) % ℓ = 1) (hℓp : (ℓ : ZMod p) ≠ 0) :
    (y : ZMod p) =
      (ℓ : ZMod p)⁻¹ *
        (((ℓ * (ℓ - 1) / 2 : ℕ) : ZMod p) -
          ((planePoleCoeff ℓ x 1 - planePoleCoeff ℓ x 0 : ℤ) : ZMod p)) := by
  have h := planePoleCoeff_jump_zmod p hℓ hx1 hx hy1 hy hxy
  have hmul : (ℓ : ZMod p) * (y : ZMod p) =
      ((ℓ * (ℓ - 1) / 2 : ℕ) : ZMod p) -
        ((planePoleCoeff ℓ x 1 - planePoleCoeff ℓ x 0 : ℤ) : ZMod p) := by
    rw [h]; ring
  rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hℓp, one_mul]

/-- Base-`B` separability of bilinear digit weights. -/
theorem bilinear_weight_baseB_separable (B g : ℕ) (r s : Fin g → ℕ) :
    (∑ t : Fin g, r t * B ^ (t : ℕ)) * (∑ u : Fin g, s u * B ^ (u : ℕ)) =
      ∑ t : Fin g, ∑ u : Fin g, B ^ ((t : ℕ) + (u : ℕ)) * (r t * s u) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pow_add]
  ring

end LHalf2CompactV2.DirectPlaneFp
