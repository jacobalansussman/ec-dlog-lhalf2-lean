import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Odd Theta Series and Translation Characters (Section 20.1)

Formalizes Section 20.1 of Eike Kiltz's paper (arXiv:2612.03048v1):
1D/4D odd theta series (`oddTheta1`, `oddTheta4`), absolute convergence (`0 < τ.im`),
antiperiodicity, oddness, `+ τ` quasi-periodicity, lattice zeros `ℤ + τℤ`,
translation character identity Eq. (20.2), and finite character orthogonality.
-/

noncomputable section
namespace LHalf2.ThetaUniformization
open Complex Real

/-- Individual term of the 1D odd theta series indexed by `k : ℤ` (`ν = 2k + 1`). -/
def oddTheta1Term (τ y : ℂ) (k : ℤ) : ℂ :=
  ((-1 : ℂ) ^ k) * Complex.exp (Complex.I * Real.pi * τ * ((2 * (k : ℂ) + 1) ^ 2 / 4) +
    Complex.I * Real.pi * (2 * (k : ℂ) + 1) * y)

/-- One-dimensional odd theta function `θ₁(τ, y)`. -/
def oddTheta1 (τ y : ℂ) : ℂ := ∑' k : ℤ, oddTheta1Term τ y k

/-- Individual term of the 4D product odd theta series indexed by `k : Fin 4 → ℤ`. -/
def oddTheta4Term (τ : ℂ) (y : Fin 4 → ℂ) (k : Fin 4 → ℤ) : ℂ :=
  ∏ i : Fin 4, oddTheta1Term τ (y i) (k i)

/-- Four-dimensional product odd theta function `Θ(y) = ∏ i, θ₁(τ, y i)`. -/
def oddTheta4 (τ : ℂ) (y : Fin 4 → ℂ) : ℂ := ∏ i : Fin 4, oddTheta1 τ (y i)

/-- Expanded 4D exponential representation (Eq. 20.1). -/
lemma oddTheta4Term_eq_exp (τ : ℂ) (y : Fin 4 → ℂ) (k : Fin 4 → ℤ) :
    oddTheta4Term τ y k = ((-1 : ℂ) ^ (∑ i : Fin 4, k i)) *
      Complex.exp (Complex.I * Real.pi * τ * ((∑ i : Fin 4, (2 * (k i : ℂ) + 1) ^ 2) / 4) +
        Complex.I * Real.pi * (∑ i : Fin 4, (2 * (k i : ℂ) + 1) * y i)) := by
  unfold oddTheta4Term oddTheta1Term
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  have hs : ∏ i : Fin 4, (-1 : ℂ) ^ k i = (-1 : ℂ) ^ (∑ i : Fin 4, k i) := by
    simp [Fin.prod_univ_four, Fin.sum_univ_four, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  rw [hs]; congr 2; simp only [Fin.sum_univ_four]; ring

/-! ### Absolute convergence -/

lemma norm_oddTheta1Term (τ y : ℂ) (k : ℤ) :
    ‖oddTheta1Term τ y k‖ =
      Real.exp (-Real.pi * τ.im * (2 * (k : ℝ) + 1) ^ 2 / 4 -
        Real.pi * (2 * (k : ℝ) + 1) * y.im) := by
  unfold oddTheta1Term
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]; congr 1
  have h1 : Complex.I * (Real.pi : ℂ) * τ * ((2 * (k : ℂ) + 1) ^ 2 / 4) =
      (((Real.pi * (2 * (k : ℝ) + 1) ^ 2 / 4 : ℝ) : ℂ)) * (Complex.I * τ) := by push_cast; ring
  have h2 : Complex.I * (Real.pi : ℂ) * (2 * (k : ℂ) + 1) * y =
      (((Real.pi * (2 * (k : ℝ) + 1) : ℝ) : ℂ)) * (Complex.I * y) := by push_cast; ring
  rw [Complex.add_re, h1, h2, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.I_mul_re, Complex.I_mul_re]; ring

lemma summable_norm_oddTheta1Term {τ : ℂ} (hτ : 0 < τ.im) (y : ℂ) :
    Summable (fun k : ℤ => ‖oddTheta1Term τ y k‖) := by
  set c : ℝ := Real.pi * τ.im / 4 with hc_def
  have hc : 0 < c := by positivity [Real.pi_pos, hτ]
  set M : ℝ := Real.pi * |y.im| with hM_def
  set C : ℝ := (M + c) ^ 2 / (4 * c) + c with hC_def
  have hgeom : Summable (fun k : ℤ => (Real.exp (-c)) ^ k.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have h := summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
    exact ⟨by simpa using h, by simpa using h⟩
  refine (hgeom.mul_left (Real.exp C)).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  rw [norm_oddTheta1Term, ← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
  set t : ℝ := |2 * (k : ℝ) + 1|
  have hknat : (k.natAbs : ℝ) ≤ t + 1 := by
    have h1 : (k.natAbs : ℝ) = |(k : ℝ)| := by simp [Int.cast_abs]
    have h2 : 2 * |(k : ℝ)| = |2 * (k : ℝ)| := by rw [abs_mul]; norm_num
    have h3 : |2 * (k : ℝ)| ≤ t + 1 := by
      simpa [t, add_sub_cancel_right] using abs_sub (2 * (k : ℝ) + 1) 1
    linarith only [h1, h2, h3, abs_nonneg (k : ℝ)]
  have hlin : -Real.pi * (2 * (k : ℝ) + 1) * y.im ≤ M * t := by
    have hle := neg_le_abs (Real.pi * (2 * (k : ℝ) + 1) * y.im)
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos] at hle; linarith only [hle, hM_def]
  have hsq : 0 ≤ c * (t - (M + c) / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  have hid : c * (t - (M + c) / (2 * c)) ^ 2 = c * t ^ 2 - (M + c) * t + (M + c) ^ 2 / (4 * c) := by
    field_simp [hc.ne']; ring
  have hck : c * (k.natAbs : ℝ) ≤ c * (t + 1) := mul_le_mul_of_nonneg_left hknat hc.le
  have hterm : -Real.pi * τ.im * (2 * (k : ℝ) + 1) ^ 2 / 4 = -c * t ^ 2 := by
    rw [hc_def, sq_abs]; ring
  linarith only [hsq, hid, hC_def, hck, hterm, hlin]

theorem summable_oddTheta1Term {τ : ℂ} (hτ : 0 < τ.im) (y : ℂ) :
    Summable (oddTheta1Term τ y) := (summable_norm_oddTheta1Term hτ y).of_norm

private def fin4Equiv : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) where
  toFun k := ((k 0, k 1), (k 2, k 3))
  invFun p i := match i with | ⟨0, _⟩ => p.1.1 | ⟨1, _⟩ => p.1.2 | ⟨2, _⟩ => p.2.1 | ⟨3, _⟩ => p.2.2
  left_inv k := by ext i; fin_cases i <;> rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

private lemma summable_norm_prod_mul {α β : Type*} {f : α → ℂ} {g : β → ℂ}
    (hf : Summable (fun a => ‖f a‖)) (hg : Summable (fun b => ‖g b‖)) :
    Summable (fun p : α × β => ‖f p.1 * g p.2‖) := by
  simpa only [norm_mul] using hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

theorem summable_norm_oddTheta4Term {τ : ℂ} (hτ : 0 < τ.im) (y : Fin 4 → ℂ) :
    Summable (fun k : Fin 4 → ℤ => ‖oddTheta4Term τ y k‖) := by
  have hall := summable_norm_prod_mul
    (summable_norm_prod_mul (summable_norm_oddTheta1Term hτ (y 0))
      (summable_norm_oddTheta1Term hτ (y 1)))
    (summable_norm_prod_mul (summable_norm_oddTheta1Term hτ (y 2))
      (summable_norm_oddTheta1Term hτ (y 3)))
  exact (fin4Equiv.summable_iff.mpr hall).congr fun k => by
    simp only [oddTheta4Term, Fin.prod_univ_four, Function.comp_apply, fin4Equiv, Equiv.coe_fn_mk,
      mul_assoc]

theorem summable_oddTheta4Term {τ : ℂ} (hτ : 0 < τ.im) (y : Fin 4 → ℂ) :
    Summable (oddTheta4Term τ y) := (summable_norm_oddTheta4Term hτ y).of_norm

theorem oddTheta4_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) (y : Fin 4 → ℂ) :
    oddTheta4 τ y = ∑' k : Fin 4 → ℤ, oddTheta4Term τ y k := by
  have h0 := summable_norm_oddTheta1Term hτ (y 0); have h1 := summable_norm_oddTheta1Term hτ (y 1)
  have h2 := summable_norm_oddTheta1Term hτ (y 2); have h3 := summable_norm_oddTheta1Term hτ (y 3)
  have eall := tsum_mul_tsum_of_summable_norm
    (summable_norm_prod_mul h0 h1) (summable_norm_prod_mul h2 h3)
  calc oddTheta4 τ y
      = (oddTheta1 τ (y 0) * oddTheta1 τ (y 1)) * (oddTheta1 τ (y 2) * oddTheta1 τ (y 3)) := by
        simp only [oddTheta4, Fin.prod_univ_four]; ring
    _ = ∑' r : (ℤ × ℤ) × (ℤ × ℤ),
          (oddTheta1Term τ (y 0) r.1.1 * oddTheta1Term τ (y 1) r.1.2) *
          (oddTheta1Term τ (y 2) r.2.1 * oddTheta1Term τ (y 3) r.2.2) := by
        unfold oddTheta1
        rw [tsum_mul_tsum_of_summable_norm h0 h1, tsum_mul_tsum_of_summable_norm h2 h3, eall]
    _ = ∑' k : Fin 4 → ℤ, oddTheta4Term τ y k := by
        rw [← fin4Equiv.tsum_eq]; exact tsum_congr fun k => by
          simp only [oddTheta4Term, Fin.prod_univ_four, fin4Equiv, Equiv.coe_fn_mk, mul_assoc]

/-! ### Antiperiodicity, oddness, quasi-periodicity, and lattice zeros -/

theorem oddTheta1_add_one (τ y : ℂ) : oddTheta1 τ (y + 1) = - oddTheta1 τ y := by
  unfold oddTheta1; rw [← tsum_neg]; refine tsum_congr fun k => ?_; unfold oddTheta1Term
  rw [show Complex.I * Real.pi * τ * ((2 * (k : ℂ) + 1) ^ 2 / 4) +
        Complex.I * Real.pi * (2 * (k : ℂ) + 1) * (y + 1) =
        (Complex.I * Real.pi * τ * ((2 * (k : ℂ) + 1) ^ 2 / 4) +
          Complex.I * Real.pi * (2 * (k : ℂ) + 1) * y) +
        ((k : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I) by ring,
    Complex.exp_add, Complex.exp_add ((k : ℂ) * _), Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_pi_mul_I]; ring

theorem oddTheta1_neg (τ y : ℂ) : oddTheta1 τ (-y) = - oddTheta1 τ y := by
  unfold oddTheta1
  let e : ℤ ≃ ℤ :=
    ⟨fun k => -k - 1, fun k => -k - 1, fun k => by dsimp; omega, fun k => by dsimp; omega⟩
  rw [← e.tsum_eq, ← tsum_neg]; refine tsum_congr fun k => ?_; simp only [e, Equiv.coe_fn_mk]
  unfold oddTheta1Term
  have hs : (-1 : ℂ) ^ (-k - 1) = - ((-1 : ℂ) ^ k) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_neg, zpow_neg_one,
      ← inv_zpow, inv_neg, inv_one]; ring
  rw [hs, show Complex.I * Real.pi * τ * ((2 * ((-k - 1 : ℤ) : ℂ) + 1) ^ 2 / 4) +
      Complex.I * Real.pi * (2 * ((-k - 1 : ℤ) : ℂ) + 1) * (-y) =
      Complex.I * Real.pi * τ * ((2 * (k : ℂ) + 1) ^ 2 / 4) +
      Complex.I * Real.pi * (2 * (k : ℂ) + 1) * y by push_cast; ring]; ring

theorem oddTheta1_zero (τ : ℂ) : oddTheta1 τ 0 = 0 := by
  have h := oddTheta1_neg τ 0; rw [neg_zero] at h; linear_combination (2 : ℂ)⁻¹ * h

theorem oddTheta1_add_tau (τ y : ℂ) :
    oddTheta1 τ (y + τ) =
      - Complex.exp (-Complex.I * Real.pi * τ - 2 * Complex.I * Real.pi * y) * oddTheta1 τ y := by
  unfold oddTheta1; rw [← tsum_mul_left, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun k => ?_; simp only [Equiv.subRight_apply, oddTheta1Term]
  have hs : (-1 : ℂ) ^ (k - 1) = - ((-1 : ℂ) ^ k) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_neg_one]; ring
  rw [hs, show Complex.I * Real.pi * τ * ((2 * ((k - 1 : ℤ) : ℂ) + 1) ^ 2 / 4) +
      Complex.I * Real.pi * (2 * ((k - 1 : ℤ) : ℂ) + 1) * (y + τ) =
      (-Complex.I * Real.pi * τ - 2 * Complex.I * Real.pi * y) +
      (Complex.I * Real.pi * τ * ((2 * (k : ℂ) + 1) ^ 2 / 4) +
        Complex.I * Real.pi * (2 * (k : ℂ) + 1) * y) by push_cast; ring, Complex.exp_add]; ring

theorem oddTheta1_eq_zero_of_lattice (τ : ℂ) (m n : ℤ) :
    oddTheta1 τ ((m : ℂ) + (n : ℂ) * τ) = 0 := by
  have hstep : ∀ y, oddTheta1 τ y = 0 → oddTheta1 τ (y + 1) = 0 ∧ oddTheta1 τ (y - 1) = 0 ∧
      oddTheta1 τ (y + τ) = 0 ∧ oddTheta1 τ (y - τ) = 0 := fun y hy => by
    refine ⟨by rw [oddTheta1_add_one, hy, neg_zero], ?_, by rw [oddTheta1_add_tau, hy, mul_zero], ?_⟩
    · have h := oddTheta1_add_one τ (y - 1); rw [sub_add_cancel, hy] at h; exact neg_eq_zero.mp h.symm
    · have h := oddTheta1_add_tau τ (y - τ); rw [sub_add_cancel, hy] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (Complex.exp_ne_zero _))
  have hm : oddTheta1 τ (m : ℂ) = 0 := by
    induction m using Int.induction_on with
    | zero => simpa using oddTheta1_zero τ
    | succ k ih => simpa [Int.cast_add, Int.cast_one] using (hstep _ ih).1
    | pred k ih =>
      rw [show ((-k - 1 : ℤ) : ℂ) = ((-k : ℤ) : ℂ) - 1 by push_cast; ring]; exact (hstep _ ih).2.1
  induction n using Int.induction_on with
  | zero => simpa using hm
  | succ k ih =>
    rw [show (m : ℂ) + ((k + 1 : ℤ) : ℂ) * τ = ((m : ℂ) + (k : ℂ) * τ) + τ by push_cast; ring]
    exact (hstep _ ih).2.2.1
  | pred k ih =>
    rw [show (m : ℂ) + ((-k - 1 : ℤ) : ℂ) * τ = ((m : ℂ) + ((-k : ℤ) : ℂ) * τ) - τ by
      push_cast; ring]; exact (hstep _ ih).2.2.2

/-! ### Translation character Eq. (20.2) and finite character orthogonality -/

/-- Translation character identity Eq. (20.2) for odd `ℓ`. -/
theorem oddTheta4_translation_char {ℓ : ℕ} (hℓ : Odd ℓ) (w k : Fin 4 → ℤ) :
    let ν : Fin 4 → ℤ := fun i => 2 * k i + 1
    ((-1 : ℂ) ^ (∑ i : Fin 4, w i)) *
      Complex.exp (Complex.I * Real.pi * (∑ i : Fin 4, (ν i : ℂ) * (w i : ℂ)) / (ℓ : ℂ)) =
    Complex.exp (2 * Complex.I * Real.pi *
      ((∑ i : Fin 4, ((ν i + (ℓ : ℤ)) / 2 : ℤ) * w i : ℤ) : ℂ) / (ℓ : ℂ)) := by
  intro ν; obtain ⟨r, hr⟩ := hℓ; have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (2 : ℂ) * ((∑ i : Fin 4, ((ν i + (ℓ : ℤ)) / 2) * w i : ℤ) : ℂ) =
      (∑ i : Fin 4, (ν i : ℂ) * (w i : ℂ)) + (ℓ : ℂ) * ((∑ i : Fin 4, w i : ℤ) : ℂ) := by
    push_cast; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (2 : ℂ) * (((ν i + (ℓ : ℤ)) / 2 : ℤ) : ℂ) = (ν i : ℂ) + (ℓ : ℂ) := by
      exact_mod_cast (by dsimp [ν]; omega : (2 : ℤ) * ((ν i + (ℓ : ℤ)) / 2) = ν i + (ℓ : ℤ))
    linear_combination (w i : ℂ) * hi
  have harg : 2 * Complex.I * Real.pi *
      ((∑ i : Fin 4, ((ν i + (ℓ : ℤ)) / 2) * w i : ℤ) : ℂ) / (ℓ : ℂ) =
      ((∑ i : Fin 4, w i : ℤ) : ℂ) * (Real.pi * Complex.I) +
      Complex.I * Real.pi * (∑ i : Fin 4, (ν i : ℂ) * (w i : ℂ)) / (ℓ : ℂ) := by
    rw [show 2 * Complex.I * Real.pi * ((∑ i : Fin 4, ((ν i + (ℓ : ℤ)) / 2) * w i : ℤ) : ℂ) =
        Complex.I * Real.pi * ((2 : ℂ) * ((∑ i : Fin 4, ((ν i + (ℓ : ℤ)) / 2) * w i : ℤ) : ℂ)) by
      ring, hsum]; field_simp [hℓne]; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- Finite additive character orthogonality modulo `ℓ > 0`. -/
theorem fin_char_orthogonality {ℓ : ℕ} (hℓ : 0 < ℓ) (a : ℤ) :
    ∑ j ∈ Finset.range ℓ,
      Complex.exp (2 * Complex.I * Real.pi * ((a * (j : ℤ) : ℤ) : ℂ) / (ℓ : ℂ)) =
    if (ℓ : ℤ) ∣ a then (ℓ : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Complex.I * Real.pi * (a : ℂ) / (ℓ : ℂ))
  have hsum : ∑ j ∈ Finset.range ℓ, Complex.exp (2 * Complex.I * Real.pi *
      ((a * (j : ℤ) : ℤ) : ℂ) / (ℓ : ℂ)) = ∑ j ∈ Finset.range ℓ, ζ ^ j :=
    Finset.sum_congr rfl fun j _ => by simp only [ζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsum]; have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  by_cases hdvd : (ℓ : ℤ) ∣ a
  · rw [if_pos hdvd]; obtain ⟨q, rfl⟩ := hdvd
    have hζ : ζ = 1 := by
      simp only [ζ, show 2 * Complex.I * Real.pi * (((ℓ : ℤ) * q : ℤ) : ℂ) / (ℓ : ℂ) =
        (q : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hℓne],
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ]
  · rw [if_neg hdvd]
    have hζne : ζ ≠ 1 := fun h1 => by
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have haEq : (a : ℂ) = (ℓ : ℂ) * (n : ℂ) := by
        have hm := congrArg (· * (ℓ : ℂ)) hn; field_simp [hℓne, h2pi] at hm; linear_combination hm
      exact hdvd ⟨n, by exact_mod_cast haEq⟩
    have hζℓ : ζ ^ ℓ = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul, show (ℓ : ℂ) * (2 * Complex.I * Real.pi * (a : ℂ) /
        (ℓ : ℂ)) = (a : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hℓne],
        Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ζ ℓ; rw [hζℓ, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne)

end LHalf2.ThetaUniformization
