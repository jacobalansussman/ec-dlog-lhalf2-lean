import LHalf2.ThetaUniformization_P1
import LHalf2.IsotropicPlane

/-!
# Odd Theta Line & Plane Restrictions (Sections 20.1–20.2)

Formalizes the finite character-orthogonality restrictions of Sections 20.1–20.2 of
Eike Kiltz's paper (arXiv:2612.03048v1):
- `line_sum_oddTheta4_eq` (Eq. 20.3): first sum restriction along `u_int`,
- `plane_sum_oddTheta4_eq`: double sum restriction along `planeV a₀ b₀ x`.
-/

noncomputable section
namespace LHalf2.ThetaUniformization
open Complex Real
open scoped Classical

private lemma oddTheta4Term_shift {ℓ : ℕ} (hℓ : Odd ℓ) (τ : ℂ) (y : Fin 4 → ℂ)
    (w k : Fin 4 → ℤ) :
    ((-1 : ℂ) ^ (∑ i : Fin 4, w i)) *
      oddTheta4Term τ (fun i => y i + (w i : ℂ) / (ℓ : ℂ)) k =
    oddTheta4Term τ y k *
      Complex.exp (2 * Complex.I * Real.pi *
        ((∑ i : Fin 4, ((2 * k i + 1 + (ℓ : ℤ)) / 2 : ℤ) * w i : ℤ) : ℂ) / (ℓ : ℂ)) := by
  rw [oddTheta4Term_eq_exp, oddTheta4Term_eq_exp]
  have hsplit :
      Complex.I * Real.pi * τ * ((∑ i : Fin 4, (2 * (k i : ℂ) + 1) ^ 2) / 4) +
        Complex.I * Real.pi * (∑ i : Fin 4, (2 * (k i : ℂ) + 1) * (y i + (w i : ℂ) / (ℓ : ℂ))) =
      (Complex.I * Real.pi * τ * ((∑ i : Fin 4, (2 * (k i : ℂ) + 1) ^ 2) / 4) +
        Complex.I * Real.pi * (∑ i : Fin 4, (2 * (k i : ℂ) + 1) * y i)) +
      Complex.I * Real.pi * (∑ i : Fin 4, ((2 * k i + 1 : ℤ) : ℂ) * (w i : ℂ)) / (ℓ : ℂ) := by
    simp only [Fin.sum_univ_four, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
      div_eq_mul_inv]; ring
  rw [hsplit, Complex.exp_add]
  have hchar := oddTheta4_translation_char hℓ w k
  dsimp only at hchar
  linear_combination
    ((-1 : ℂ) ^ (∑ i : Fin 4, k i) *
      Complex.exp (Complex.I * Real.pi * τ * ((∑ i : Fin 4, (2 * (k i : ℂ) + 1) ^ 2) / 4) +
        Complex.I * Real.pi * (∑ i : Fin 4, (2 * (k i : ℂ) + 1) * y i))) * hchar

private lemma dvd_half_shift_iff {ℓ : ℕ} (hℓ : Odd ℓ) (u k : Fin 4 → ℤ) :
    (ℓ : ℤ) ∣ (∑ i : Fin 4, ((2 * k i + 1 + (ℓ : ℤ)) / 2) * u i) ↔
    (ℓ : ℤ) ∣ (∑ i : Fin 4, (2 * k i + 1) * u i) := by
  obtain ⟨r, hr⟩ := hℓ
  have hrZ : (ℓ : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hr
  have h2 : 2 * (∑ i : Fin 4, ((2 * k i + 1 + (ℓ : ℤ)) / 2) * u i) =
      (∑ i : Fin 4, (2 * k i + 1) * u i) + (ℓ : ℤ) * (∑ i : Fin 4, u i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : 2 * ((2 * k i + 1 + (ℓ : ℤ)) / 2) = 2 * k i + 1 + (ℓ : ℤ) := by omega
    linear_combination (u i) * hi
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨2 * q - ∑ i : Fin 4, u i, by linear_combination -h2 + 2 * hq⟩
  · rintro ⟨q, hq⟩
    refine ⟨(∑ i : Fin 4, ((2 * k i + 1 + (ℓ : ℤ)) / 2) * u i) -
      (r : ℤ) * (q + ∑ i : Fin 4, u i), ?_⟩
    linear_combination -(∑ i : Fin 4, ((2 * k i + 1 + (ℓ : ℤ)) / 2) * u i) * hrZ -
      (r : ℤ) * h2 - (r : ℤ) * hq

/-- First sum restriction along `u_int` (Eq. 20.3). -/
theorem line_sum_oddTheta4_eq {ℓ : ℕ} (hℓ : Odd ℓ) {τ : ℂ} (hτ : 0 < τ.im)
    (y : Fin 4 → ℂ) (u_int : Fin 4 → ℤ) :
    ∑ j ∈ Finset.range ℓ,
      ((-1 : ℂ) ^ (∑ i : Fin 4, (j : ℤ) * u_int i)) *
        oddTheta4 τ (fun i => y i + ((j : ℤ) * u_int i : ℂ) / (ℓ : ℂ)) =
    (ℓ : ℂ) * ∑' k : Fin 4 → ℤ,
      if (ℓ : ℤ) ∣ (∑ i : Fin 4, (2 * k i + 1) * u_int i)
      then oddTheta4Term τ y k else 0 := by
  have hℓpos : 0 < ℓ := by obtain ⟨r, hr⟩ := hℓ; omega
  have hpt : ∀ (j : ℕ) (k : Fin 4 → ℤ),
      ((-1 : ℂ) ^ (∑ i : Fin 4, (j : ℤ) * u_int i)) *
        oddTheta4Term τ (fun i => y i + ((j : ℤ) * u_int i : ℂ) / (ℓ : ℂ)) k =
      oddTheta4Term τ y k * Complex.exp (2 * Complex.I * Real.pi *
        (((∑ i : Fin 4, ((2 * k i + 1 + (ℓ : ℤ)) / 2) * u_int i) * (j : ℤ) : ℤ) : ℂ) /
          (ℓ : ℂ)) := fun j k => by
    have hsh := oddTheta4Term_shift hℓ τ y (fun i => (j : ℤ) * u_int i) k
    have harg : (∑ i : Fin 4, ((2 * k i + 1 + (ℓ : ℤ)) / 2) * ((j : ℤ) * u_int i)) =
        (∑ i : Fin 4, ((2 * k i + 1 + (ℓ : ℤ)) / 2) * u_int i) * (j : ℤ) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    simpa only [Int.cast_mul, harg] using hsh
  have hterm : ∀ j : ℕ,
      ((-1 : ℂ) ^ (∑ i : Fin 4, (j : ℤ) * u_int i)) *
        oddTheta4 τ (fun i => y i + ((j : ℤ) * u_int i : ℂ) / (ℓ : ℂ)) =
      ∑' k : Fin 4 → ℤ, oddTheta4Term τ y k * Complex.exp (2 * Complex.I * Real.pi *
        (((∑ i : Fin 4, ((2 * k i + 1 + (ℓ : ℤ)) / 2) * u_int i) * (j : ℤ) : ℤ) : ℂ) /
          (ℓ : ℂ)) := fun j => by
    rw [oddTheta4_eq_tsum hτ, ← tsum_mul_left]; exact tsum_congr (hpt j)
  have hsum : ∀ j ∈ Finset.range ℓ, Summable (fun k : Fin 4 → ℤ =>
      oddTheta4Term τ y k * Complex.exp (2 * Complex.I * Real.pi *
        (((∑ i : Fin 4, ((2 * k i + 1 + (ℓ : ℤ)) / 2) * u_int i) * (j : ℤ) : ℤ) : ℂ) /
          (ℓ : ℂ))) := fun j _ =>
    ((summable_oddTheta4Term hτ (fun i => y i + ((j : ℤ) * u_int i : ℂ) / (ℓ : ℂ))).mul_left
      ((-1 : ℂ) ^ (∑ i : Fin 4, (j : ℤ) * u_int i))).congr (hpt j)
  calc ∑ j ∈ Finset.range ℓ,
        ((-1 : ℂ) ^ (∑ i : Fin 4, (j : ℤ) * u_int i)) *
          oddTheta4 τ (fun i => y i + ((j : ℤ) * u_int i : ℂ) / (ℓ : ℂ))
      = ∑ j ∈ Finset.range ℓ, ∑' k : Fin 4 → ℤ, oddTheta4Term τ y k *
          Complex.exp (2 * Complex.I * Real.pi *
            (((∑ i : Fin 4, ((2 * k i + 1 + (ℓ : ℤ)) / 2) * u_int i) * (j : ℤ) : ℤ) : ℂ) /
              (ℓ : ℂ)) := Finset.sum_congr rfl fun j _ => hterm j
    _ = ∑' k : Fin 4 → ℤ, ∑ j ∈ Finset.range ℓ, oddTheta4Term τ y k *
          Complex.exp (2 * Complex.I * Real.pi *
            (((∑ i : Fin 4, ((2 * k i + 1 + (ℓ : ℤ)) / 2) * u_int i) * (j : ℤ) : ℤ) : ℂ) /
              (ℓ : ℂ)) := (Summable.tsum_finsetSum hsum).symm
    _ = ∑' k : Fin 4 → ℤ, (ℓ : ℂ) *
          (if (ℓ : ℤ) ∣ (∑ i : Fin 4, (2 * k i + 1) * u_int i)
           then oddTheta4Term τ y k else 0) := tsum_congr fun k => by
        rw [← Finset.mul_sum, fin_char_orthogonality hℓpos]
        simp only [dvd_half_shift_iff hℓ]
        split_ifs <;> ring
    _ = _ := tsum_mul_left

private lemma mem_planeV_iff_dvd_uv {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (x : ZMod ℓ)
    {u_int v_int : Fin 4 → ℤ}
    (hu : ∀ i, (u_int i : ZMod ℓ) = uVec a₀ b₀ x i)
    (hv : ∀ i, (v_int i : ZMod ℓ) = vVec a₀ b₀ x i) (ν : Fin 4 → ℤ) :
    (fun i => (ν i : ZMod ℓ)) ∈ planeV a₀ b₀ x ↔
      (ℓ : ℤ) ∣ (∑ i : Fin 4, ν i * u_int i) ∧ (ℓ : ℤ) ∣ (∑ i : Fin 4, ν i * v_int i) := by
  have hdu : (ℓ : ℤ) ∣ (∑ i : Fin 4, ν i * u_int i) ↔
      (fun i => (ν i : ZMod ℓ)) ⬝ᵥ uVec a₀ b₀ x = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, hu]
  have hdv : (ℓ : ℤ) ∣ (∑ i : Fin 4, ν i * v_int i) ↔
      (fun i => (ν i : ZMod ℓ)) ⬝ᵥ vVec a₀ b₀ x = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, hv]
  rw [planeV_self_orthogonal hodd hab x, hdu, hdv]
  constructor
  · intro h
    exact ⟨h _ (Submodule.subset_span (by simp)), h _ (Submodule.subset_span (by simp))⟩
  · rintro ⟨h1, h2⟩ z hz
    rcases (mem_planeV_iff z).mp hz with ⟨α, β, rfl⟩
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, h1, h2, mul_zero, add_zero]

/-- Double sum restriction along `u_int, v_int` lifting `planeV a₀ b₀ x`. -/
theorem plane_sum_oddTheta4_eq {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (x : ZMod ℓ)
    {u_int v_int : Fin 4 → ℤ}
    (hu : ∀ i, (u_int i : ZMod ℓ) = uVec a₀ b₀ x i)
    (hv : ∀ i, (v_int i : ZMod ℓ) = vVec a₀ b₀ x i)
    {τ : ℂ} (hτ : 0 < τ.im) (y : Fin 4 → ℂ) :
    ∑ j ∈ Finset.range ℓ, ∑ k ∈ Finset.range ℓ,
      ((-1 : ℂ) ^ (∑ i : Fin 4, ((j : ℤ) * u_int i + (k : ℤ) * v_int i))) *
        oddTheta4 τ (fun i => y i + (((j : ℤ) * u_int i + (k : ℤ) * v_int i : ℤ) : ℂ) / (ℓ : ℂ)) =
    ((ℓ : ℂ) ^ 2) * ∑' n : Fin 4 → ℤ,
      if (fun i => ((2 * n i + 1 : ℤ) : ZMod ℓ)) ∈ planeV a₀ b₀ x
      then oddTheta4Term τ y n else 0 := by
  have hℓodd : Odd ℓ := (Fact.out : ℓ.Prime).odd_of_ne_two hodd
  have hℓpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  let au : (Fin 4 → ℤ) → ℤ := fun n => ∑ i : Fin 4, ((2 * n i + 1 + (ℓ : ℤ)) / 2) * u_int i
  let av : (Fin 4 → ℤ) → ℤ := fun n => ∑ i : Fin 4, ((2 * n i + 1 + (ℓ : ℤ)) / 2) * v_int i
  let F : ℕ → ℕ → (Fin 4 → ℤ) → ℂ := fun j k n =>
    oddTheta4Term τ y n *
      Complex.exp (2 * Complex.I * Real.pi * ((au n * (j : ℤ) : ℤ) : ℂ) / (ℓ : ℂ)) *
      Complex.exp (2 * Complex.I * Real.pi * ((av n * (k : ℤ) : ℤ) : ℂ) / (ℓ : ℂ))
  have hpoint : ∀ (j k : ℕ) (n : Fin 4 → ℤ),
      ((-1 : ℂ) ^ (∑ i : Fin 4, ((j : ℤ) * u_int i + (k : ℤ) * v_int i))) *
        oddTheta4Term τ (fun i => y i + (((j : ℤ) * u_int i + (k : ℤ) * v_int i : ℤ) : ℂ) / (ℓ : ℂ)) n =
      F j k n := fun j k n => by
    have hsh := oddTheta4Term_shift hℓodd τ y (fun i => (j : ℤ) * u_int i + (k : ℤ) * v_int i) n
    have harg : (∑ i : Fin 4, ((2 * n i + 1 + (ℓ : ℤ)) / 2) *
          ((j : ℤ) * u_int i + (k : ℤ) * v_int i)) =
        au n * (j : ℤ) + av n * (k : ℤ) := by
      simp only [au, av, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsh, harg]
    simp only [F, Int.cast_add, mul_add, add_div, Complex.exp_add, mul_assoc]
  have hFsum : ∀ j k, Summable (F j k) := fun j k =>
    ((summable_oddTheta4Term hτ _).mul_left _).congr (hpoint j k)
  have hinner : ∀ j : ℕ, ∑ k ∈ Finset.range ℓ,
      ((-1 : ℂ) ^ (∑ i : Fin 4, ((j : ℤ) * u_int i + (k : ℤ) * v_int i))) *
        oddTheta4 τ (fun i => y i + (((j : ℤ) * u_int i + (k : ℤ) * v_int i : ℤ) : ℂ) / (ℓ : ℂ)) =
      ∑' n : Fin 4 → ℤ, ∑ k ∈ Finset.range ℓ, F j k n := fun j => by
    rw [Summable.tsum_finsetSum (fun k _ => hFsum j k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [oddTheta4_eq_tsum hτ, ← tsum_mul_left]
    exact tsum_congr (hpoint j k)
  have houter_sum : ∀ j ∈ Finset.range ℓ, Summable (fun n => ∑ k ∈ Finset.range ℓ, F j k n) :=
    fun j _ => summable_sum fun k _ => hFsum j k
  calc ∑ j ∈ Finset.range ℓ, ∑ k ∈ Finset.range ℓ,
        ((-1 : ℂ) ^ (∑ i : Fin 4, ((j : ℤ) * u_int i + (k : ℤ) * v_int i))) *
          oddTheta4 τ (fun i => y i + (((j : ℤ) * u_int i + (k : ℤ) * v_int i : ℤ) : ℂ) / (ℓ : ℂ))
      = ∑ j ∈ Finset.range ℓ, ∑' n : Fin 4 → ℤ, ∑ k ∈ Finset.range ℓ, F j k n :=
        Finset.sum_congr rfl fun j _ => hinner j
    _ = ∑' n : Fin 4 → ℤ, ∑ j ∈ Finset.range ℓ, ∑ k ∈ Finset.range ℓ, F j k n :=
        (Summable.tsum_finsetSum houter_sum).symm
    _ = ∑' n : Fin 4 → ℤ, ((ℓ : ℂ) ^ 2) *
          (if (fun i => ((2 * n i + 1 : ℤ) : ZMod ℓ)) ∈ planeV a₀ b₀ x
           then oddTheta4Term τ y n else 0) := tsum_congr fun n => by
        have hfac : ∑ j ∈ Finset.range ℓ, ∑ k ∈ Finset.range ℓ, F j k n =
            oddTheta4Term τ y n *
              (∑ j ∈ Finset.range ℓ,
                Complex.exp (2 * Complex.I * Real.pi * ((au n * (j : ℤ) : ℤ) : ℂ) / (ℓ : ℂ))) *
              (∑ k ∈ Finset.range ℓ,
                Complex.exp (2 * Complex.I * Real.pi * ((av n * (k : ℤ) : ℤ) : ℂ) / (ℓ : ℂ))) := by
          simp only [F, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [hfac, fin_char_orthogonality hℓpos, fin_char_orthogonality hℓpos]
        simp only [au, av, mem_planeV_iff_dvd_uv hodd hab x hu hv, dvd_half_shift_iff hℓodd]
        by_cases h1 : (ℓ : ℤ) ∣ ∑ i : Fin 4, (2 * n i + 1) * u_int i <;>
          by_cases h2 : (ℓ : ℤ) ∣ ∑ i : Fin 4, (2 * n i + 1) * v_int i <;>
          simp [h1, h2]
        ring
    _ = _ := tsum_mul_left

end LHalf2.ThetaUniformization
