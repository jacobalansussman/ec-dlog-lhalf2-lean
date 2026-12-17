import LHalf2.MinkowskiLattice_P1
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Unimodular Integral Lattice Orthogonal Splitting (Phase 2)

Induction on dimension `k ≤ 4` proving that every `k`-dimensional integral unimodular lattice
admits an orthonormal `ℤ`-basis (`exists_orthonormal_change_of_basis`), via PID kernel basis
extension and Householder block-diagonal reduction.
-/

namespace LHalf2

open Module
open scoped Matrix

private lemma extend_unit_row {k : ℕ} (G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hGsym : Gᵀ = G) (c : Fin (k + 1) → ℤ)
    (hc : ∑ i, ∑ j, c i * c j * G i j = 1) :
    ∃ Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ,
      |(Q.det : ℝ)| = 1 ∧ Q 0 = c ∧
      ∀ i : Fin k, (Q * G * Qᵀ) 0 i.succ = 0 ∧ (Q * G * Qᵀ) i.succ 0 = 0 := by
  let φ : (Fin (k + 1) → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun x => ∑ i, ∑ j, x i * c j * G i j
      map_add' := fun x y => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hφc : φ c = 1 := hc
  let e : (Fin (k + 1) → ℤ) ≃ₗ[ℤ] ℤ × LinearMap.ker φ :=
    { toFun := fun x => (φ x, ⟨x - φ x • c, by
        rw [LinearMap.mem_ker, map_sub, map_smul, hφc, smul_eq_mul, mul_one, sub_self]⟩)
      invFun := fun p => p.1 • c + p.2.1
      map_add' := fun x y => by
        apply Prod.ext
        · exact map_add φ x y
        · apply Subtype.ext; ext i; simp [map_add]; ring
      map_smul' := fun r x => by
        apply Prod.ext
        · exact map_smul φ r x
        · apply Subtype.ext; ext i
          change (r • x - φ (r • x) • c) i = (r • (x - φ x • c)) i
          rw [map_smul φ r x]; simp; ring
      left_inv := fun x => by ext i; simp
      right_inv := fun ⟨t, ⟨y, hy⟩⟩ => by
        have hφty : φ (t • c + y) = t := by
          rw [map_add, map_smul, hφc, LinearMap.mem_ker.mp hy, smul_eq_mul, mul_one, add_zero]
        apply Prod.ext
        · exact hφty
        · apply Subtype.ext; ext i
          change ((t • c + y) - φ (t • c + y) • c) i = y i
          rw [hφty]; simp }
  obtain ⟨m, bker⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin (k + 1))) (LinearMap.ker φ)
  let bProd : Basis (Unit ⊕ Fin m) ℤ (Fin (k + 1) → ℤ) :=
    ((Basis.singleton Unit ℤ).prod bker).map e.symm
  have hmk : m = k := by
    have hcard := Fintype.card_eq.mpr ⟨(Pi.basisFun ℤ (Fin (k + 1))).indexEquiv bProd⟩
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_unit] at hcard; omega
  subst hmk
  let idxEquiv : Unit ⊕ Fin m ≃ Fin (m + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (Sum.inl ()) Sum.inr
      left_inv := fun s => by cases s <;> simp
      right_inv := fun i => Fin.cases (by simp) (fun _ => by simp) i }
  let bQ : Basis (Fin (m + 1)) ℤ (Fin (m + 1) → ℤ) := bProd.reindex idxEquiv
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of bQ
  have hQ0 : Q 0 = c := by
    ext j; simp [Q, bQ, bProd, idxEquiv, e]
  have hQker : ∀ i : Fin m, φ (Q i.succ) = 0 := fun i => by
    have hmem : Q i.succ = (bker i).1 := by ext j; simp [Q, bQ, bProd, idxEquiv, e]
    rw [hmem]; exact (bker i).2
  have hdet : |(Q.det : ℝ)| = 1 := by
    have hmul := Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun ℤ (Fin (m + 1))) bQ
    have hto : (Pi.basisFun ℤ (Fin (m + 1))).toMatrix bQ = Qᵀ := by
      ext i j; simp [Q, Basis.toMatrix_apply]
    have hd : Q.det * (bQ.toMatrix (Pi.basisFun ℤ (Fin (m + 1)))).det = 1 := by
      have := congrArg Matrix.det hmul
      rw [hto, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this; exact this
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hd) with h | h <;> simp [h]
  refine ⟨Q, hdet, hQ0, fun i => ?_⟩
  have h0i : (Q * G * Qᵀ) i.succ 0 = 0 := by
    have h : ∑ a, ∑ b, Q i.succ a * c b * G a b = 0 := hQker i
    rw [← h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hQ0, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hi0 : (Q * G * Qᵀ) 0 i.succ = 0 := by
    have hsym : (Q * G * Qᵀ)ᵀ = Q * G * Qᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hGsym,
        Matrix.mul_assoc]
    rw [← hsym, Matrix.transpose_apply]; exact h0i
  exact ⟨hi0, h0i⟩

/-- Every integral unimodular lattice of dimension `k ≤ 4` admits an orthonormal `ℤ`-basis. -/
theorem exists_orthonormal_change_of_basis :
    ∀ (k : ℕ), k ≤ 4 → ∀ (B : Matrix (Fin k) (Fin k) ℝ) (_hdet : |B.det| = 1)
      (G : Matrix (Fin k) (Fin k) ℤ) (_hG : B * Bᵀ = G.map (Int.cast : ℤ → ℝ)),
      ∃ U : Matrix (Fin k) (Fin k) ℤ,
        (U.map (Int.cast : ℤ → ℝ) * B) * (U.map (Int.cast : ℤ → ℝ) * B)ᵀ = 1
  | 0, _, _, _, _, _ => ⟨1, Subsingleton.elim _ _⟩
  | k + 1, hk, B, hdet, G, hG => by
    have hGsym : Gᵀ = G := by
      ext i j; apply Int.cast_injective (α := ℝ)
      have := congrFun (congrFun (Matrix.transpose_mul B Bᵀ) i) j
      simp only [Matrix.transpose_transpose, hG, Matrix.transpose_apply, Matrix.map_apply] at this ⊢
      exact this
    obtain ⟨c, hcR⟩ := exists_unit_vec_of_unimodular (by omega) hk B hdet G hG
    have hcZ : ∑ i, ∑ j, c i * c j * G i j = 1 := by
      apply Int.cast_injective (α := ℝ)
      rw [Int.cast_one, ← hcR]
      have hGij : ∀ i j, (G i j : ℝ) = ∑ l, B i l * B j l := fun i j => by
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using (congrFun (congrFun hG i) j).symm
      simp only [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul, hGij,
        Finset.sum_mul, Finset.mul_sum]
      calc ∑ i, ∑ j, ∑ l, (c i : ℝ) * (c j : ℝ) * (B i l * B j l)
          = ∑ i, ∑ l, ∑ j, (c i : ℝ) * (c j : ℝ) * (B i l * B j l) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ l, ∑ i, ∑ j, (c i : ℝ) * (c j : ℝ) * (B i l * B j l) := Finset.sum_comm
        _ = ∑ l, ∑ j, ∑ i, (c i : ℝ) * (c j : ℝ) * (B i l * B j l) :=
            Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ l, ∑ j, ∑ i, (c i : ℝ) * B i l * ((c j : ℝ) * B j l) := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun i _ => by ring
    obtain ⟨Q, hQdet, hQ0, hQorth⟩ := extend_unit_row G hGsym c hcZ
    let Qℝ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Q.map Int.cast
    let B₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Qℝ * B
    have hB₁_gram : B₁ * B₁ᵀ = (Q * G * Qᵀ).map (Int.cast : ℤ → ℝ) := by
      have h1 : B₁ * B₁ᵀ = Qℝ * (B * Bᵀ) * Qℝᵀ := by
        simp [B₁, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [h1, hG]; ext i j
      simp [Qℝ, Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul]
    have hB₁0_dot : B₁ 0 ⬝ᵥ B₁ 0 = 1 := by
      have h00 : (Q * G * Qᵀ) 0 0 = 1 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hQ0, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hsymG : ∀ i j, G j i = G i j := fun i j => congrFun (congrFun hGsym i) j
        simpa [hsymG, mul_assoc, mul_left_comm, mul_comm] using hcZ
      have : (B₁ * B₁ᵀ) 0 0 = 1 := by rw [hB₁_gram, Matrix.map_apply, h00, Int.cast_one]
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using this
    obtain ⟨hHsym, hHorth, hHdet, hHmv⟩ := householder_props hB₁0_dot
    let H := householder (B₁ 0)
    let B₂ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := B₁ * H
    have hB₂_gram : B₂ * B₂ᵀ = B₁ * B₁ᵀ := by
      calc B₂ * B₂ᵀ = B₁ * (H * Hᵀ) * B₁ᵀ := by simp [B₂, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = B₁ * B₁ᵀ := by rw [hHorth, Matrix.mul_one]
    have hB₂_row0 : B₂ 0 = Pi.single 0 1 := by
      ext j
      have hsym' : ∀ l, H l j = H j l := fun l => by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hHsym j) l
      have := congrFun hHmv j
      simpa [B₂, Matrix.mul_apply, Matrix.mulVec, dotProduct, hsym', mul_comm] using this
    have hB₂_col0 : ∀ i : Fin k, B₂ i.succ 0 = 0 := fun i => by
      have hd : B₂ i.succ ⬝ᵥ B₂ 0 = 0 := by
        have h := congrFun (congrFun hB₂_gram i.succ) 0
        rw [hB₁_gram] at h
        simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, (hQorth i).2] using h
      simpa [hB₂_row0, dotProduct, Pi.single_apply] using hd
    let B' : Matrix (Fin k) (Fin k) ℝ := B₂.submatrix Fin.succ Fin.succ
    have hB'det : |B'.det| = 1 := by
      have hdet2 : B₂.det = B'.det := by
        rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
        · simp [B', hB₂_row0]
        · intro j _ hj; simp [hB₂_row0, Pi.single_eq_of_ne hj]
        · simp
      rw [← hdet2]
      simp only [B₂, B₁, Qℝ, H, Matrix.det_mul, abs_mul, intCast_map_det, hQdet, hdet, hHdet,
        one_mul]
    let G' : Matrix (Fin k) (Fin k) ℤ := (Q * G * Qᵀ).submatrix Fin.succ Fin.succ
    have hG' : B' * B'ᵀ = G'.map (Int.cast : ℤ → ℝ) := by
      ext i j
      have h := congrFun (congrFun hB₂_gram i.succ) j.succ
      rw [hB₁_gram] at h
      simp only [B', G', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        Matrix.map_apply, Fin.sum_univ_succ, hB₂_col0, zero_mul, zero_add] at h ⊢
      exact h
    obtain ⟨U', hU'⟩ := exists_orthonormal_change_of_basis k (by omega) B' hB'det G' hG'
    let U₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
      Matrix.of (Fin.cons (Pi.single 0 1) (fun i => Fin.cons 0 (U' i)))
    let U₁ℝ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := U₁.map Int.cast
    let P : Matrix (Fin k) (Fin k) ℝ := U'.map Int.cast * B'
    refine ⟨U₁ * Q, ?_⟩
    have hmap : (U₁ * Q).map (Int.cast : ℤ → ℝ) * B = U₁ℝ * B₁ := by
      rw [intCast_map_mul, Matrix.mul_assoc]
    have hgram_eq : (U₁ℝ * B₁) * (U₁ℝ * B₁)ᵀ = (U₁ℝ * B₂) * (U₁ℝ * B₂)ᵀ := by
      calc (U₁ℝ * B₁) * (U₁ℝ * B₁)ᵀ = U₁ℝ * (B₁ * B₁ᵀ) * U₁ℝᵀ := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = U₁ℝ * (B₂ * B₂ᵀ) * U₁ℝᵀ := by rw [hB₂_gram]
        _ = (U₁ℝ * B₂) * (U₁ℝ * B₂)ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hmap, hgram_eq]
    have hblk : U₁ℝ * B₂ = Matrix.of (Fin.cons (Pi.single 0 1) (fun i => Fin.cons 0 (P i))) := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j <;>
          simp [U₁ℝ, U₁, Matrix.mul_apply, Fin.sum_univ_succ, hB₂_row0]
      · refine Fin.cases ?_ (fun j' => ?_) j <;>
          simp [U₁ℝ, U₁, P, B', Matrix.mul_apply, Fin.sum_univ_succ, hB₂_col0, hB₂_row0]
    rw [hblk]; ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Ne.symm (Fin.succ_ne_zero _)]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · have hP : P * Pᵀ = 1 := hU'
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Matrix.one_apply] using
        congrFun (congrFun hP i') j'

end LHalf2
