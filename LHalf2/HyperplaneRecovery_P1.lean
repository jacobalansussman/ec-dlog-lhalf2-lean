import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Data.Matrix.Basic

/-!
# Hyperplane Detection on `𝔽_r^4` & Projective Normal Recovery (Section 21, Part 1)

Formalizes the finite-field hyperplane detection and projective normal recovery steps of
Section 21 of `papers/2612.03048v1.txt` (lines 2516–2535):
- Linear independence of the rows of `M mod r` (`rows_linearIndependent_zmod`),
- Hyperplane detection in the union of 4 hyperplanes (`hyperplane_in_union_four`),
- Projective normal squared-form recovery (`projective_normal_sq_form`).
-/

namespace LHalf2

open scoped Matrix

lemma natCast_ne_zero_of_ne_prime {r ℓ : ℕ} [Fact r.Prime] [Fact ℓ.Prime] (hrℓ : r ≠ ℓ) :
    (ℓ : ZMod r) ≠ 0 := by
  intro h
  have hdvd : r ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ r).mp h
  exact hrℓ ((Nat.prime_dvd_prime_iff_eq (Fact.out : r.Prime) (Fact.out : ℓ.Prime)).mp hdvd)

lemma matrix_mul_transpose_zmod {r ℓ : ℕ} {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMMt : M * Mᵀ = (ℓ : ℤ) • 1) :
    (M.map (Int.cast : ℤ → ZMod r)) * (M.map (Int.cast : ℤ → ZMod r))ᵀ = (ℓ : ZMod r) • 1 := by
  ext i j
  have h := congrArg (Int.cast : ℤ → ZMod r) (congrFun (congrFun hMMt i) j)
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

lemma row_dot_self_zmod {r ℓ : ℕ} {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMMt : M * Mᵀ = (ℓ : ℤ) • 1) (i : Fin 4) :
    (M.map (Int.cast : ℤ → ZMod r)) i ⬝ᵥ (M.map (Int.cast : ℤ → ZMod r)) i = (ℓ : ZMod r) := by
  have h := congrFun (congrFun (matrix_mul_transpose_zmod (r := r) hMMt) i) i
  simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h

/-- The rows of `M mod r` are linearly independent over `ZMod r` whenever `r ≠ ℓ` are prime. -/
theorem rows_linearIndependent_zmod {r ℓ : ℕ} [Fact r.Prime] [Fact ℓ.Prime] (hrℓ : r ≠ ℓ)
    {M : Matrix (Fin 4) (Fin 4) ℤ} (hMMt : M * Mᵀ = (ℓ : ℤ) • 1) :
    LinearIndependent (ZMod r) (fun i : Fin 4 => (M.map (Int.cast : ℤ → ZMod r)) i) := by
  set Mr := M.map (Int.cast : ℤ → ZMod r)
  have hMr : Mr * Mrᵀ = (ℓ : ZMod r) • 1 := matrix_mul_transpose_zmod hMMt
  have hℓr : (ℓ : ZMod r) ≠ 0 := natCast_ne_zero_of_ne_prime hrℓ
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvm : c ᵥ* Mr = 0 := by
    ext j
    have hj := congrFun hc j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
  have hscaled : (ℓ : ZMod r) • c = 0 := by
    calc (ℓ : ZMod r) • c = c ᵥ* ((ℓ : ZMod r) • (1 : Matrix (Fin 4) (Fin 4) (ZMod r))) := by
            simp [Matrix.vecMul_smul]
      _ = c ᵥ* (Mr * Mrᵀ) := by rw [hMr]
      _ = (c ᵥ* Mr) ᵥ* Mrᵀ := by rw [Matrix.vecMul_vecMul]
      _ = 0 := by rw [hvm, Matrix.zero_vecMul]
  intro i
  exact (mul_eq_zero.mp (congrFun hscaled i)).resolve_left hℓr

/-- The union of the four hyperplanes `{z ∈ 𝔽_r^4 : (M mod r)_i · z = 0}`. -/
def zeroUnion {r : ℕ} (Mr : Matrix (Fin 4) (Fin 4) (ZMod r)) : Set (Fin 4 → ZMod r) :=
  {z : Fin 4 → ZMod r | ∃ i : Fin 4, Mr i ⬝ᵥ z = 0}

private def dotLin {r : ℕ} (w : Fin 4 → ZMod r) : (Fin 4 → ZMod r) →ₗ[ZMod r] ZMod r where
  toFun z := w ⬝ᵥ z
  map_add' x y := dotProduct_add w x y
  map_smul' c x := by simp [dotProduct_smul]

private lemma hyperplane_finrank {r : ℕ} [Fact r.Prime] {w : Fin 4 → ZMod r} (hw : w ≠ 0) :
    Module.finrank (ZMod r) (LinearMap.ker (dotLin w)) = 3 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
  have hrange : LinearMap.range (dotLin w) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro a
    refine ⟨Pi.single k ((w k)⁻¹ * a), ?_⟩
    simp only [dotLin, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.single_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  have hrk := LinearMap.finrank_range_add_finrank_ker (dotLin w)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrk
  omega

private lemma ker_le_ker_implies_smul {r : ℕ} [Fact r.Prime] {w v : Fin 4 → ZMod r}
    (hw : w ≠ 0) (hv : v ≠ 0) (hle : LinearMap.ker (dotLin w) ≤ LinearMap.ker (dotLin v)) :
    ∃ c : ZMod r, c ≠ 0 ∧ w = c • v := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
  let z₀ : Fin 4 → ZMod r := Pi.single k (w k)⁻¹
  have hz₀ : w ⬝ᵥ z₀ = 1 := by
    simp only [z₀, dotProduct, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact mul_inv_cancel₀ hk
  let a : ZMod r := v ⬝ᵥ z₀
  have hdot : ∀ z : Fin 4 → ZMod r, v ⬝ᵥ z = a * (w ⬝ᵥ z) := fun z => by
    have hmem : z - (w ⬝ᵥ z) • z₀ ∈ LinearMap.ker (dotLin w) := by
      simp [dotLin, dotProduct_sub, dotProduct_smul, hz₀]
    have hv0 : v ⬝ᵥ (z - (w ⬝ᵥ z) • z₀) = 0 := hle hmem
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hv0
    linear_combination hv0
  have hv_eq : v = a • w := by
    ext j
    have h := hdot (Pi.single j 1)
    simpa [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] using h
  have ha : a ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hv_eq; exact hv hv_eq
  exact ⟨a⁻¹, inv_ne_zero ha, by rw [hv_eq, smul_smul, inv_mul_cancel₀ ha, one_smul]⟩

/-- **Hyperplane Detection (Section 21):** For a prime `r > 4` with `r ≠ ℓ`, any hyperplane
contained in the union of the four hyperplanes of `M mod r` must coincide with one of them. -/
theorem hyperplane_in_union_four {r ℓ : ℕ} [Fact r.Prime] [Fact ℓ.Prime]
    (hr4 : 4 < r) (hrℓ : r ≠ ℓ) {M : Matrix (Fin 4) (Fin 4) ℤ} (hMMt : M * Mᵀ = (ℓ : ℤ) • 1)
    {w : Fin 4 → ZMod r} (hw : w ≠ 0)
    (hsub : {z : Fin 4 → ZMod r | w ⬝ᵥ z = 0} ⊆ zeroUnion (M.map (Int.cast : ℤ → ZMod r))) :
    ∃ i : Fin 4, ∃ c : ZMod r, c ≠ 0 ∧ w = c • (M.map (Int.cast : ℤ → ZMod r)) i := by
  classical
  set Mr := M.map (Int.cast : ℤ → ZMod r)
  by_contra hnot
  push Not at hnot
  have hℓr : (ℓ : ZMod r) ≠ 0 := natCast_ne_zero_of_ne_prime hrℓ
  have hAcard : (Finset.univ.filter (fun z : Fin 4 → ZMod r => w ⬝ᵥ z = 0)).card = r ^ 3 := by
    have heq : (Finset.univ.filter (fun z : Fin 4 → ZMod r => w ⬝ᵥ z = 0)).card =
        Fintype.card (LinearMap.ker (dotLin w)) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
    rw [heq, Module.card_eq_pow_finrank (K := ZMod r), hyperplane_finrank hw, ZMod.card]
  have hinter : ∀ i : Fin 4,
      (Finset.univ.filter (fun z : Fin 4 → ZMod r => w ⬝ᵥ z = 0 ∧ Mr i ⬝ᵥ z = 0)).card ≤ r ^ 2 := by
    intro i
    have hri : Mr i ≠ 0 := by
      intro h0
      have h : Mr i ⬝ᵥ Mr i = (ℓ : ZMod r) := row_dot_self_zmod (r := r) hMMt i
      rw [h0, zero_dotProduct] at h
      exact hℓr h.symm
    set H := LinearMap.ker (dotLin w)
    set I := H ⊓ LinearMap.ker (dotLin (Mr i))
    have hlt : I < H := lt_of_le_of_ne inf_le_left fun heq => by
      have hle : H ≤ LinearMap.ker (dotLin (Mr i)) := by rw [← heq]; exact inf_le_right
      obtain ⟨c, hc, hwc⟩ := ker_le_ker_implies_smul hw hri hle
      exact hnot i c hc hwc
    have hfr : Module.finrank (ZMod r) I ≤ 2 := by
      have := Submodule.finrank_lt_finrank_of_lt hlt
      rw [hyperplane_finrank hw] at this
      omega
    have heq : (Finset.univ.filter (fun z : Fin 4 → ZMod r => w ⬝ᵥ z = 0 ∧ Mr i ⬝ᵥ z = 0)).card =
        Fintype.card I := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
    rw [heq, Module.card_eq_pow_finrank (K := ZMod r), ZMod.card]
    exact Nat.pow_le_pow_right (Fact.out : r.Prime).pos hfr
  have hcover : Finset.univ.filter (fun z : Fin 4 → ZMod r => w ⬝ᵥ z = 0) ⊆
      Finset.univ.biUnion (fun i : Fin 4 =>
        Finset.univ.filter (fun z : Fin 4 → ZMod r => w ⬝ᵥ z = 0 ∧ Mr i ⬝ᵥ z = 0)) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hz ⊢
    obtain ⟨i, hi⟩ := hsub hz
    exact ⟨i, hz, hi⟩
  have hle : r ^ 3 ≤ 4 * r ^ 2 := by
    calc r ^ 3 = (Finset.univ.filter (fun z : Fin 4 → ZMod r => w ⬝ᵥ z = 0)).card := hAcard.symm
      _ ≤ (Finset.univ.biUnion (fun i : Fin 4 =>
            Finset.univ.filter (fun z : Fin 4 → ZMod r => w ⬝ᵥ z = 0 ∧ Mr i ⬝ᵥ z = 0))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ i : Fin 4,
            (Finset.univ.filter (fun z : Fin 4 → ZMod r => w ⬝ᵥ z = 0 ∧ Mr i ⬝ᵥ z = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 4, r ^ 2 := Finset.sum_le_sum fun i _ => hinter i
      _ = 4 * r ^ 2 := by simp
  have hlt : 4 * r ^ 2 < r ^ 3 := by
    calc 4 * r ^ 2 < r * r ^ 2 := Nat.mul_lt_mul_of_pos_right hr4 (pow_pos (Fact.out : r.Prime).pos 2)
      _ = r ^ 3 := by ring
  omega

/-- **Projective Normal Squared-Form Recovery (Section 21):** Any nonzero scalar multiple
`w = c • row_i` uniquely determines `(row_i · z)^2` modulo `r` without knowing `c` or `i`. -/
theorem projective_normal_sq_form {r ℓ : ℕ} [Fact r.Prime] [Fact ℓ.Prime] (hrℓ : r ≠ ℓ)
    {M : Matrix (Fin 4) (Fin 4) ℤ} (hMMt : M * Mᵀ = (ℓ : ℤ) • 1)
    {w : Fin 4 → ZMod r} {i : Fin 4} {c : ZMod r} (hc : c ≠ 0)
    (hw : w = c • (M.map (Int.cast : ℤ → ZMod r)) i) :
    w ⬝ᵥ w = c ^ 2 * (ℓ : ZMod r) ∧ w ⬝ᵥ w ≠ 0 ∧
    ∀ z : Fin 4 → ZMod r,
      (ℓ : ZMod r) * (w ⬝ᵥ z) ^ 2 * (w ⬝ᵥ w)⁻¹ =
        ((M.map (Int.cast : ℤ → ZMod r)) i ⬝ᵥ z) ^ 2 := by
  set Mr := M.map (Int.cast : ℤ → ZMod r)
  have hℓr : (ℓ : ZMod r) ≠ 0 := natCast_ne_zero_of_ne_prime hrℓ
  have hdot : Mr i ⬝ᵥ Mr i = (ℓ : ZMod r) := row_dot_self_zmod hMMt i
  have hww : w ⬝ᵥ w = c ^ 2 * (ℓ : ZMod r) := by
    rw [hw, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hdot]; ring
  have hww_ne : w ⬝ᵥ w ≠ 0 := by
    rw [hww]; exact mul_ne_zero (pow_ne_zero 2 hc) hℓr
  refine ⟨hww, hww_ne, fun z => ?_⟩
  rw [hww, hw, smul_dotProduct, smul_eq_mul, mul_pow]
  field_simp [hc, hℓr]

end LHalf2
