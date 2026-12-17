import LHalf2.IsotropicPlane
import LHalf2.MinkowskiLattice_P2
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Minkowski Orthogonal Lattice Basis for `Λ_X` (Lemma 16.1 & Section 20.3)

Formalizes Lemma 16.1 of `papers/2612.03048v1.txt` (lines 1934–1949) unconditionally:
- Defines `planeLattice a₀ b₀ X : AddSubgroup (Fin 4 → ℤ)`,
- Computes its index `ℓ^2` in `ℤ^4`,
- Applies `exists_orthonormal_change_of_basis` to `ℓ^(-1/2) • planeLattice X` to prove
  `minkowski_orthogonal_basis` (Lemma 16.1),
- Proves `row_sum_odd` (each row of `M` has odd sum, needed in Section 20.3).
-/

namespace LHalf2

open Module
open scoped Matrix

/-- The integer lattice `Λ_X = {z ∈ ℤ^4 : z mod ℓ ∈ V_X}`. -/
def planeLattice {ℓ : ℕ} (a₀ b₀ X : ZMod ℓ) : AddSubgroup (Fin 4 → ℤ) where
  carrier := {z | (fun i => (z i : ZMod ℓ)) ∈ planeV a₀ b₀ X}
  add_mem' {x y} hx hy := by
    have : (fun i => ((x + y) i : ZMod ℓ)) = (fun i => (x i : ZMod ℓ)) + (fun i => (y i : ZMod ℓ)) := by
      ext i; simp
    rw [Set.mem_setOf_eq, this]; exact (planeV a₀ b₀ X).add_mem hx hy
  zero_mem' := by
    change (fun _ : Fin 4 => ((0 : ℤ) : ZMod ℓ)) ∈ planeV a₀ b₀ X
    convert (planeV a₀ b₀ X).zero_mem; simp
  neg_mem' {x} hx := by
    have : (fun i => ((-x) i : ZMod ℓ)) = -(fun i => (x i : ZMod ℓ)) := by ext i; simp
    rw [Set.mem_setOf_eq, this]; exact (planeV a₀ b₀ X).neg_mem hx

private lemma planeLattice_index {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (X : ZMod ℓ) :
    (planeLattice a₀ b₀ X).index = ℓ ^ 2 := by
  classical
  let red : (Fin 4 → ℤ) →+ (Fin 4 → ZMod ℓ) :=
    { toFun := fun z i => (z i : ZMod ℓ)
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp }
  let ψ := (QuotientAddGroup.mk' (planeV a₀ b₀ X).toAddSubgroup).comp red
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    exact ⟨fun i => ((w i).val : ℤ), by simp [ψ, red]⟩
  have hker : ψ.ker = planeLattice a₀ b₀ X := by
    ext z; simp [ψ, red, planeLattice, QuotientAddGroup.eq_zero_iff]
  have heq := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)
  rw [AddSubgroup.index, Nat.card_congr heq.toEquiv]
  have hVcard : Nat.card (planeV a₀ b₀ X) = ℓ ^ 2 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod ℓ),
      planeV_finrank hodd hab X, ZMod.card]
  have htot : Nat.card (Fin 4 → ZMod ℓ) = ℓ ^ 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hmul : Nat.card ((Fin 4 → ZMod ℓ) ⧸ (planeV a₀ b₀ X).toAddSubgroup) * ℓ ^ 2 = ℓ ^ 4 := by
    rw [← hVcard, ← htot]
    exact AddSubgroup.index_mul_card (planeV a₀ b₀ X).toAddSubgroup
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : ℓ.Prime).pos 2) (hmul.trans (by ring))

/-- **Lemma 16.1** (`papers/2612.03048v1.txt`, lines 1934–1949):
The lattice `Λ_X = {z ∈ ℤ^4 : z mod ℓ ∈ V_X}` has an integer basis matrix `M` with
`Mᵀ * M = M * Mᵀ = ℓ • 1`, all rows reducing into `V_X`, and `ker(M mod ℓ) = V_X`. -/
theorem minkowski_orthogonal_basis {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (X : ZMod ℓ) :
    ∃ M : Matrix (Fin 4) (Fin 4) ℤ,
      Mᵀ * M = (ℓ : ℤ) • 1 ∧
      M * Mᵀ = (ℓ : ℤ) • 1 ∧
      (∀ i : Fin 4, (fun j => (M i j : ZMod ℓ)) ∈ planeV a₀ b₀ X) ∧
      (∀ z : Fin 4 → ZMod ℓ, (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ X) := by
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (Fact.out : ℓ.Prime).pos
  have hℓne : (ℓ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨m, bN⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin 4)) (planeLattice a₀ b₀ X).toIntSubmodule
  have hm4 : m = 4 := by
    have hle : m ≤ 4 := by
      have h1 := Submodule.finrank_le (planeLattice a₀ b₀ X).toIntSubmodule
      rw [Module.finrank_eq_card_basis bN, Module.finrank_eq_card_basis (Pi.basisFun ℤ (Fin 4)),
        Fintype.card_fin, Fintype.card_fin] at h1; exact h1
    have hge : 4 ≤ m := by
      let f : Fin 4 → (planeLattice a₀ b₀ X).toIntSubmodule := fun i =>
        ⟨(ℓ : ℤ) • (Pi.single i (1 : ℤ) : Fin 4 → ℤ), by
          change (fun j => (((ℓ : ℤ) • (Pi.single i (1 : ℤ) : Fin 4 → ℤ)) j : ZMod ℓ)) ∈ planeV a₀ b₀ X
          convert (planeV a₀ b₀ X).zero_mem; simp⟩
      have hli : LinearIndependent ℤ f := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h := congrFun (congrArg Subtype.val hg) i
        simp only [f, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ZeroMemClass.coe_zero,
          Pi.zero_apply] at h
        exact (mul_eq_zero.mp h).resolve_right hℓne
      simpa [Module.finrank_eq_card_basis bN] using hli.fintype_card_le_finrank
    omega
  subst hm4
  let B₀ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i => (bN i).1
  have hdet0 : B₀.det.natAbs = ℓ ^ 2 := by
    rw [← planeLattice_index hodd hab X,
      AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin 4)) (planeLattice a₀ b₀ X) bN]
    congr 1; rw [← Matrix.det_transpose]; rfl
  have hdvd : ∀ i j, (ℓ : ℤ) ∣ (B₀ * B₀ᵀ) i j := fun i j => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcast : (((B₀ * B₀ᵀ) i j : ℤ) : ZMod ℓ) =
        (fun k => (B₀ i k : ZMod ℓ)) ⬝ᵥ (fun k => (B₀ j k : ZMod ℓ)) := by
      simp [Matrix.mul_apply, dotProduct]
    rw [hcast]
    exact (planeV_self_orthogonal hodd hab X _).mp (bN i).2 _ (bN j).2
  let G : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => (B₀ * B₀ᵀ) i j / (ℓ : ℤ)
  let B : Matrix (Fin 4) (Fin 4) ℝ := (1 / Real.sqrt ℓ) • B₀.map Int.cast
  have hBdet : |B.det| = 1 := by
    have habs : |(B₀.det : ℝ)| = (ℓ : ℝ) ^ 2 := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, hdet0]; push_cast; rfl
    rw [Matrix.det_smul, Fintype.card_fin, intCast_map_det, abs_mul, abs_pow,
      abs_of_pos (by positivity : 0 < 1 / Real.sqrt ℓ), habs]
    have hsq : Real.sqrt ℓ ^ 2 = (ℓ : ℝ) := Real.sq_sqrt hℓpos.le
    rw [div_pow, one_pow, show Real.sqrt ℓ ^ 4 = (Real.sqrt ℓ ^ 2) ^ 2 by ring, hsq]
    field_simp [hℓpos.ne']
  have hBG : B * Bᵀ = G.map (Int.cast : ℤ → ℝ) := by
    ext i j
    have hmul : (B * Bᵀ) i j = (1 / (ℓ : ℝ)) * ((B₀ * B₀ᵀ) i j : ℝ) := by
      simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsq : Real.sqrt ℓ * Real.sqrt ℓ = (ℓ : ℝ) := Real.mul_self_sqrt hℓpos.le
      calc 1 / Real.sqrt ℓ * (B₀ i k : ℝ) * (1 / Real.sqrt ℓ * (B₀ j k : ℝ))
          = (1 / (Real.sqrt ℓ * Real.sqrt ℓ)) * ((B₀ i k : ℝ) * (B₀ j k : ℝ)) := by ring
        _ = 1 / (ℓ : ℝ) * ((B₀ i k : ℝ) * (B₀ j k : ℝ)) := by rw [hsq]
    rw [hmul, Matrix.map_apply]
    change 1 / (ℓ : ℝ) * ((B₀ * B₀ᵀ) i j : ℝ) = (((B₀ * B₀ᵀ) i j / (ℓ : ℤ) : ℤ) : ℝ)
    obtain ⟨q, hq⟩ := hdvd i j
    rw [hq, Int.mul_ediv_cancel_left _ hℓne]; push_cast; field_simp [hℓpos.ne']
  obtain ⟨U, hU⟩ := exists_orthonormal_change_of_basis 4 le_rfl B hBdet G hBG
  let M : Matrix (Fin 4) (Fin 4) ℤ := U * B₀
  have hMMt : M * Mᵀ = (ℓ : ℤ) • 1 := by
    let Mℝ : Matrix (Fin 4) (Fin 4) ℝ := M.map Int.cast
    have hUB : U.map (Int.cast : ℤ → ℝ) * B = (1 / Real.sqrt ℓ) • Mℝ := by
      rw [Matrix.mul_smul, ← intCast_map_mul]
    ext i j; apply Int.cast_injective (α := ℝ)
    have h1 := congrFun (congrFun hU i) j
    rw [hUB, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h1
    have hsq : (1 / Real.sqrt ℓ) * (1 / Real.sqrt ℓ) = 1 / (ℓ : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hℓpos.le]
    rw [hsq, Matrix.smul_apply, smul_eq_mul] at h1
    have h2 : (Mℝ * Mℝᵀ) i j = (ℓ : ℝ) * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
      have := congrArg ((ℓ : ℝ) * ·) h1; dsimp only at this
      field_simp [hℓpos.ne'] at this; linarith only [this]
    simpa [Mℝ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Int.cast_sum,
      Int.cast_mul] using h2
  have hMtM : Mᵀ * M = (ℓ : ℤ) • 1 := by
    let Mℚ : Matrix (Fin 4) (Fin 4) ℚ := M.map Int.cast
    have hℓℚ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
    have hr : Mℚ * ((ℓ : ℚ)⁻¹ • Mℚᵀ) = 1 := by
      rw [Matrix.mul_smul]
      have hq : Mℚ * Mℚᵀ = (ℓ : ℚ) • 1 := by
        ext i j; simpa [Mℚ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
          congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hMMt i) j)
      rw [hq, smul_smul, inv_mul_cancel₀ hℓℚ, one_smul]
    have hl : ((ℓ : ℚ)⁻¹ • Mℚᵀ) * Mℚ = 1 := mul_eq_one_comm.mp hr
    ext i j; apply Int.cast_injective (α := ℚ)
    have h := congrArg ((ℓ : ℚ) * ·) (congrFun (congrFun hl i) j)
    dsimp only at h
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hℓℚ,
      one_mul] at h
    simpa [Mℚ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hrows : ∀ i : Fin 4, (fun j => (M i j : ZMod ℓ)) ∈ planeV a₀ b₀ X := fun i => by
    have hrow : M i = ∑ k, U i k • (bN k).1 := by ext j; simp [M, B₀, Matrix.mul_apply]
    have hmem : M i ∈ planeLattice a₀ b₀ X := by
      rw [hrow]; exact AddSubgroup.sum_mem _ fun k _ => AddSubgroup.zsmul_mem _ (bN k).2 _
    exact hmem
  refine ⟨M, hMtM, hMMt, hrows, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · let zZ : Fin 4 → ℤ := fun j => ((z j).val : ℤ)
    have hdvd_mv : ∀ i, (ℓ : ℤ) ∣ (M.mulVec zZ) i := fun i => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [zZ, Matrix.mulVec, dotProduct] using congrFun hz i
    let y : Fin 4 → ℤ := fun i => (M.mulVec zZ) i / (ℓ : ℤ)
    have hMy : M.mulVec zZ = (ℓ : ℤ) • y := by
      ext i; obtain ⟨q, hq⟩ := hdvd_mv i; simp [y, hq, Int.mul_ediv_cancel_left _ hℓne]
    have hrec : zZ = Mᵀ.mulVec y := by
      have h1 : (ℓ : ℤ) • zZ = (ℓ : ℤ) • Mᵀ.mulVec y := by
        calc (ℓ : ℤ) • zZ = ((ℓ : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)).mulVec zZ := by simp
          _ = (Mᵀ * M).mulVec zZ := by rw [hMtM]
          _ = Mᵀ.mulVec (M.mulVec zZ) := by rw [Matrix.mulVec_mulVec]
          _ = (ℓ : ℤ) • Mᵀ.mulVec y := by rw [hMy, Matrix.mulVec_smul]
      ext j; exact mul_left_cancel₀ hℓne (congrFun h1 j)
    have hz_eq : z = ∑ i : Fin 4, (y i : ZMod ℓ) • (fun j => (M i j : ZMod ℓ)) := by
      ext j
      simpa [zZ, Matrix.mulVec, dotProduct, mul_comm] using
        congrArg (Int.cast : ℤ → ZMod ℓ) (congrFun hrec j)
    rw [hz_eq]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hrows i)
  · ext i; exact (planeV_self_orthogonal hodd hab X _).mp (hrows i) z hz

/-- Each row of `M` has odd sum, since `∑ j, (M i j)^2 = ℓ` is odd and `a^2 ≡ a [ZMOD 2]`. -/
theorem row_sum_odd {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {M : Matrix (Fin 4) (Fin 4) ℤ} (hMMt : M * Mᵀ = (ℓ : ℤ) • 1) (i : Fin 4) :
    Odd (∑ j : Fin 4, M i j) := by
  have hsq_sum : ∑ j : Fin 4, (M i j) ^ 2 = (ℓ : ℤ) := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congrFun (congrFun hMMt i) i
  have hℓodd : Odd (ℓ : ℤ) := by
    obtain ⟨k, hk⟩ := (Fact.out : ℓ.Prime).odd_of_ne_two hodd
    exact ⟨k, by omega⟩
  have heven : Even ((∑ j : Fin 4, (M i j) ^ 2) - ∑ j : Fin 4, M i j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.even_sum _ fun j _ => ?_
    obtain ⟨q, hq⟩ | ⟨q, hq⟩ := Int.even_or_odd (M i j)
    · exact ⟨2 * q ^ 2 - q, by rw [hq]; ring⟩
    · exact ⟨2 * q ^ 2 + q, by rw [hq]; ring⟩
  obtain ⟨r, hr⟩ := hℓodd
  obtain ⟨t, ht⟩ := heven
  exact ⟨r - t, by omega⟩

end LHalf2
