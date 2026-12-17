import LHalf2.ThetaUniformization_P2a
import LHalf2.MinkowskiLattice

/-!
# Odd Theta Bijection via `Mᵀ` and Fourfold Factorization (Section 20.3)

Formalizes Section 20.3 of Eike Kiltz's paper (arXiv:2612.03048v1):
- Bijection between odd lattice indices in `planeV a₀ b₀ x` and `(Fin 4 → ℤ)` via `Mᵀ`,
- Exact sign, norm, and dot-product preservation under `Mᵀ`,
- `plane_sum_oddTheta4_factor`: exact fourfold factorization of the plane sum,
- `plane_sum_eq_zero_of_M_mulVec_lattice`: vanishing whenever `(M Z)_i ∈ (1/ℓ)ℤ + τℤ`.
-/

noncomputable section
namespace LHalf2.ThetaUniformization
open Complex Real
open scoped Matrix Classical

/-- Fixed sign `(-1)^(∑_i ((∑_j M_{ij}) - 1) / 2)` from the odd row sums of `M`. -/
def signM (M : Matrix (Fin 4) (Fin 4) ℤ) : ℂ :=
  (-1 : ℂ) ^ (∑ i : Fin 4, ((∑ j : Fin 4, M i j) - 1) / 2)

theorem signM_ne_zero (M : Matrix (Fin 4) (Fin 4) ℤ) : signM M ≠ 0 :=
  zpow_ne_zero _ (by norm_num)

private def mapIndex (M : Matrix (Fin 4) (Fin 4) ℤ) (m : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun j => (∑ i : Fin 4, M i j * m i) + ((∑ i : Fin 4, M i j) - 1) / 2

private lemma col_sum_odd {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {M : Matrix (Fin 4) (Fin 4) ℤ} (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (j : Fin 4) :
    Odd (∑ i : Fin 4, M i j) := by
  have h := row_sum_odd hodd (M := Mᵀ) (by simpa [Matrix.transpose_transpose] using hMtM) j
  simpa [Matrix.transpose_apply] using h

private lemma mapIndex_mulVec {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {M : Matrix (Fin 4) (Fin 4) ℤ} (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (m : Fin 4 → ℤ) (j : Fin 4) :
    2 * mapIndex M m j + 1 = Mᵀ.mulVec (fun i => 2 * m i + 1) j := by
  obtain ⟨c, hc⟩ := col_sum_odd hodd hMtM j
  have hdiv : 2 * (((∑ i : Fin 4, M i j) - 1) / 2) + 1 = ∑ i : Fin 4, M i j := by omega
  simp only [mapIndex, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [mul_add, add_assoc, hdiv, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma mapIndex_injective {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {M : Matrix (Fin 4) (Fin 4) ℤ} (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (hMMt : M * Mᵀ = (ℓ : ℤ) • 1) :
    Function.Injective (mapIndex M) := by
  intro m₁ m₂ h
  have hℓne : (ℓ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have hmv : Mᵀ.mulVec (fun i => 2 * m₁ i + 1) = Mᵀ.mulVec (fun i => 2 * m₂ i + 1) := by
    ext j; rw [← mapIndex_mulVec hodd hMtM, ← mapIndex_mulVec hodd hMtM, h]
  have hmul : (ℓ : ℤ) • (fun i => 2 * m₁ i + 1) = (ℓ : ℤ) • (fun i => 2 * m₂ i + 1) := by
    calc (ℓ : ℤ) • (fun i => 2 * m₁ i + 1)
        = (M * Mᵀ).mulVec (fun i => 2 * m₁ i + 1) := by rw [hMMt]; simp
      _ = M.mulVec (Mᵀ.mulVec (fun i => 2 * m₁ i + 1)) := by rw [Matrix.mulVec_mulVec]
      _ = (M * Mᵀ).mulVec (fun i => 2 * m₂ i + 1) := by rw [hmv, ← Matrix.mulVec_mulVec]
      _ = (ℓ : ℤ) • (fun i => 2 * m₂ i + 1) := by rw [hMMt]; simp
  ext i
  have hi : (ℓ : ℤ) * (2 * m₁ i + 1) = (ℓ : ℤ) * (2 * m₂ i + 1) := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hmul i
  have h2 := mul_left_cancel₀ hℓne hi
  omega

private lemma mem_planeV_iff_exists_mulVec {ℓ : ℕ} [Fact ℓ.Prime]
    {a₀ b₀ x : ZMod ℓ} {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMtM : Mᵀ * M = (ℓ : ℤ) • 1)
    (hrows : ∀ i : Fin 4, (fun j => (M i j : ZMod ℓ)) ∈ planeV a₀ b₀ x)
    (hker : ∀ z : Fin 4 → ZMod ℓ, (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x)
    (ν : Fin 4 → ℤ) :
    (fun j => (ν j : ZMod ℓ)) ∈ planeV a₀ b₀ x ↔ ∃ μ : Fin 4 → ℤ, ν = Mᵀ.mulVec μ := by
  have hℓne : (ℓ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  constructor
  · intro hν
    have hz := (hker _).mpr hν
    have hdvd : ∀ i, (ℓ : ℤ) ∣ (M.mulVec ν) i := fun i => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [Matrix.mulVec, dotProduct] using congrFun hz i
    let μ : Fin 4 → ℤ := fun i => (M.mulVec ν) i / (ℓ : ℤ)
    have hMν : M.mulVec ν = (ℓ : ℤ) • μ := by
      ext i; obtain ⟨q, hq⟩ := hdvd i; simp [μ, hq, Int.mul_ediv_cancel_left _ hℓne]
    refine ⟨μ, ?_⟩
    have h1 : (ℓ : ℤ) • ν = (ℓ : ℤ) • Mᵀ.mulVec μ := by
      calc (ℓ : ℤ) • ν = (Mᵀ * M).mulVec ν := by rw [hMtM]; simp
        _ = Mᵀ.mulVec (M.mulVec ν) := by rw [Matrix.mulVec_mulVec]
        _ = (ℓ : ℤ) • Mᵀ.mulVec μ := by rw [hMν, Matrix.mulVec_smul]
    ext j; exact mul_left_cancel₀ hℓne (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun h1 j)
  · rintro ⟨μ, rfl⟩
    have heq : (fun j => (Mᵀ.mulVec μ j : ZMod ℓ)) =
        ∑ i : Fin 4, (μ i : ZMod ℓ) • (fun j => (M i j : ZMod ℓ)) := by
      ext j; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [heq]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hrows i)

private lemma mapIndex_surj_of_mem_planeV {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ x : ZMod ℓ} {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (hMMt : M * Mᵀ = (ℓ : ℤ) • 1)
    (hrows : ∀ i : Fin 4, (fun j => (M i j : ZMod ℓ)) ∈ planeV a₀ b₀ x)
    (hker : ∀ z : Fin 4 → ZMod ℓ, (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x)
    {n : Fin 4 → ℤ} (hn : (fun j => ((2 * n j + 1 : ℤ) : ZMod ℓ)) ∈ planeV a₀ b₀ x) :
    n ∈ Set.range (mapIndex M) := by
  obtain ⟨μ, hμ⟩ := (mem_planeV_iff_exists_mulVec hMtM hrows hker (fun j => 2 * n j + 1)).mp hn
  have hμodd : ∀ i : Fin 4, Odd (μ i) := fun i => by
    have hmul : (ℓ : ℤ) * μ i = ∑ j : Fin 4, M i j * (2 * n j + 1) := by
      have h1 : (ℓ : ℤ) • μ = M.mulVec (fun j => 2 * n j + 1) := by
        calc (ℓ : ℤ) • μ = (M * Mᵀ).mulVec μ := by rw [hMMt]; simp
          _ = M.mulVec (Mᵀ.mulVec μ) := by rw [Matrix.mulVec_mulVec]
          _ = M.mulVec (fun j => 2 * n j + 1) := by rw [← hμ]
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun h1 i
    obtain ⟨r, hr⟩ := row_sum_odd hodd hMMt i
    have hsum_odd : Odd (∑ j : Fin 4, M i j * (2 * n j + 1)) := by
      refine ⟨(∑ j : Fin 4, M i j * n j) + r, ?_⟩
      have hlin : ∑ j : Fin 4, M i j * (2 * n j + 1) =
          2 * (∑ j : Fin 4, M i j * n j) + ∑ j : Fin 4, M i j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      omega
    rw [← hmul] at hsum_odd
    rcases Int.even_or_odd (μ i) with ⟨t, ht⟩ | hodd_i
    · exfalso; obtain ⟨s, hs⟩ := hsum_odd
      have h2 : 2 * ((ℓ : ℤ) * t) = 2 * s + 1 := by rw [ht] at hs; linear_combination hs
      omega
    · exact hodd_i
  refine ⟨fun i => (μ i - 1) / 2, ?_⟩
  ext j
  have h2eq : 2 * mapIndex M (fun i => (μ i - 1) / 2) j + 1 = 2 * n j + 1 := by
    rw [mapIndex_mulVec hodd hMtM]
    have hfun : (fun i => 2 * ((μ i - 1) / 2) + 1) = μ := by
      ext i; obtain ⟨t, ht⟩ := hμodd i; omega
    rw [hfun]; exact (congrFun hμ j).symm
  omega

private lemma mapIndex_sign {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {M : Matrix (Fin 4) (Fin 4) ℤ} (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (hMMt : M * Mᵀ = (ℓ : ℤ) • 1)
    (m : Fin 4 → ℤ) :
    ((-1 : ℂ) ^ (∑ j : Fin 4, mapIndex M m j)) = signM M * ((-1 : ℂ) ^ (∑ i : Fin 4, m i)) := by
  have hr : ∀ i : Fin 4, 2 * (((∑ j : Fin 4, M i j) - 1) / 2) + 1 = ∑ j : Fin 4, M i j :=
    fun i => by obtain ⟨t, ht⟩ := row_sum_odd hodd hMMt i; omega
  have hc : ∀ j : Fin 4, 2 * (((∑ i : Fin 4, M i j) - 1) / 2) + 1 = ∑ i : Fin 4, M i j :=
    fun j => by obtain ⟨t, ht⟩ := col_sum_odd hodd hMtM j; omega
  have hrc : ∑ j : Fin 4, ((∑ i : Fin 4, M i j) - 1) / 2 =
      ∑ i : Fin 4, ((∑ j : Fin 4, M i j) - 1) / 2 := by
    have h1 : 2 * (∑ j : Fin 4, ((∑ i : Fin 4, M i j) - 1) / 2) + 4 =
        ∑ j : Fin 4, ∑ i : Fin 4, M i j := by
      rw [Finset.mul_sum]; trans ∑ j : Fin 4, (2 * (((∑ i : Fin 4, M i j) - 1) / 2) + 1)
      · simp [Finset.sum_add_distrib]
      · exact Finset.sum_congr rfl fun j _ => hc j
    have h2 : 2 * (∑ i : Fin 4, ((∑ j : Fin 4, M i j) - 1) / 2) + 4 =
        ∑ i : Fin 4, ∑ j : Fin 4, M i j := by
      rw [Finset.mul_sum]; trans ∑ i : Fin 4, (2 * (((∑ j : Fin 4, M i j) - 1) / 2) + 1)
      · simp [Finset.sum_add_distrib]
      · exact Finset.sum_congr rfl fun i _ => hr i
    rw [Finset.sum_comm] at h1; omega
  have hsum_eq : ∑ j : Fin 4, mapIndex M m j =
      2 * (∑ i : Fin 4, (((∑ j : Fin 4, M i j) - 1) / 2) * m i) +
        (∑ i : Fin 4, ((∑ j : Fin 4, M i j) - 1) / 2) + (∑ i : Fin 4, m i) := by
    simp only [mapIndex, Finset.sum_add_distrib, hrc]
    have hswap : ∑ j : Fin 4, ∑ i : Fin 4, M i j * m i =
        2 * (∑ i : Fin 4, (((∑ j : Fin 4, M i j) - 1) / 2) * m i) + ∑ i : Fin 4, m i := by
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]; (conv_lhs => rw [← hr i]); ring
    omega
  have hneg1 : (-1 : ℂ) ≠ 0 := by norm_num
  rw [hsum_eq, zpow_add₀ hneg1, zpow_add₀ hneg1, zpow_mul]
  have hsq : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  rw [hsq, one_zpow, one_mul]; rfl

private lemma oddTheta4Term_mapIndex {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {M : Matrix (Fin 4) (Fin 4) ℤ} (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (hMMt : M * Mᵀ = (ℓ : ℤ) • 1)
    (τ : ℂ) (Z : Fin 4 → ℂ) (m : Fin 4 → ℤ) :
    oddTheta4Term τ (fun j => (ℓ : ℂ) * Z j) (mapIndex M m) =
    signM M * oddTheta4Term ((ℓ : ℂ) * τ) (fun i => (ℓ : ℂ) * ∑ j : Fin 4, (M i j : ℂ) * Z j) m := by
  let μ : Fin 4 → ℤ := fun i => 2 * m i + 1
  let ν : Fin 4 → ℤ := fun j => 2 * mapIndex M m j + 1
  have hν : ν = Mᵀ.mulVec μ := funext fun j => mapIndex_mulVec hodd hMtM m j
  have hnorm : ∑ j : Fin 4, (2 * (mapIndex M m j : ℂ) + 1) ^ 2 =
      (ℓ : ℂ) * ∑ i : Fin 4, (2 * (m i : ℂ) + 1) ^ 2 := by
    have hint : ∑ j : Fin 4, (ν j) ^ 2 = (ℓ : ℤ) * ∑ i : Fin 4, (μ i) ^ 2 := by
      have hdot : ν ⬝ᵥ ν = (ℓ : ℤ) * (μ ⬝ᵥ μ) := by
        calc ν ⬝ᵥ ν = (Mᵀ.mulVec μ) ⬝ᵥ (Mᵀ.mulVec μ) := by rw [hν]
          _ = (μ ᵥ* M) ⬝ᵥ (Mᵀ.mulVec μ) := by rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
          _ = μ ⬝ᵥ (M.mulVec (Mᵀ.mulVec μ)) := (Matrix.dotProduct_mulVec μ M (Mᵀ.mulVec μ)).symm
          _ = μ ⬝ᵥ ((M * Mᵀ).mulVec μ) := by rw [Matrix.mulVec_mulVec]
          _ = μ ⬝ᵥ ((ℓ : ℤ) • μ) := by rw [hMMt, Matrix.smul_mulVec, Matrix.one_mulVec]
          _ = (ℓ : ℤ) * (μ ⬝ᵥ μ) := by rw [dotProduct_smul, smul_eq_mul]
      simpa [dotProduct, sq] using hdot
    simpa [ν, μ] using congrArg (Int.cast : ℤ → ℂ) hint
  have hdotZ : ∑ j : Fin 4, (2 * (mapIndex M m j : ℂ) + 1) * ((ℓ : ℂ) * Z j) =
      ∑ i : Fin 4, (2 * (m i : ℂ) + 1) * ((ℓ : ℂ) * ∑ j : Fin 4, (M i j : ℂ) * Z j) := by
    have hνC : ∀ j : Fin 4, (2 * (mapIndex M m j : ℂ) + 1) =
        ∑ i : Fin 4, (M i j : ℂ) * (2 * (m i : ℂ) + 1) := fun j => by
      simpa [ν, μ, Matrix.mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℂ) (congrFun hν j)
    calc ∑ j : Fin 4, (2 * (mapIndex M m j : ℂ) + 1) * ((ℓ : ℂ) * Z j)
        = ∑ j : Fin 4, ∑ i : Fin 4, (M i j : ℂ) * (2 * (m i : ℂ) + 1) * ((ℓ : ℂ) * Z j) :=
          Finset.sum_congr rfl fun j _ => by rw [hνC j, Finset.sum_mul]
      _ = ∑ i : Fin 4, ∑ j : Fin 4, (M i j : ℂ) * (2 * (m i : ℂ) + 1) * ((ℓ : ℂ) * Z j) :=
          Finset.sum_comm
      _ = ∑ i : Fin 4, (2 * (m i : ℂ) + 1) * ((ℓ : ℂ) * ∑ j : Fin 4, (M i j : ℂ) * Z j) :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [oddTheta4Term_eq_exp, oddTheta4Term_eq_exp, mapIndex_sign hodd hMtM hMMt, hnorm, hdotZ,
    mul_assoc]
  congr 3; ring

/-- **Main Theorem (Section 20.3)**: Exact fourfold factorization of the plane sum over `V_X`. -/
theorem plane_sum_oddTheta4_factor {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (x : ZMod ℓ)
    {u_int v_int : Fin 4 → ℤ}
    (hu : ∀ i, (u_int i : ZMod ℓ) = uVec a₀ b₀ x i)
    (hv : ∀ i, (v_int i : ZMod ℓ) = vVec a₀ b₀ x i)
    {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (hMMt : M * Mᵀ = (ℓ : ℤ) • 1)
    (hrows : ∀ i : Fin 4, (fun j => (M i j : ZMod ℓ)) ∈ planeV a₀ b₀ x)
    (hker : ∀ z : Fin 4 → ZMod ℓ, (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x)
    {τ : ℂ} (hτ : 0 < τ.im) (Z : Fin 4 → ℂ) :
    ∑ j ∈ Finset.range ℓ, ∑ k ∈ Finset.range ℓ,
      ((-1 : ℂ) ^ (∑ i : Fin 4, ((j : ℤ) * u_int i + (k : ℤ) * v_int i))) *
        oddTheta4 τ (fun i => (ℓ : ℂ) * Z i + (((j : ℤ) * u_int i + (k : ℤ) * v_int i : ℤ) : ℂ) / (ℓ : ℂ)) =
    ((ℓ : ℂ) ^ 2) * signM M *
      ∏ i : Fin 4, oddTheta1 ((ℓ : ℂ) * τ) ((ℓ : ℂ) * ∑ j : Fin 4, (M i j : ℂ) * Z j) := by
  rw [plane_sum_oddTheta4_eq hodd hab x hu hv hτ]
  have hinj := mapIndex_injective hodd hMtM hMMt
  have hsupp : Function.support (fun n : Fin 4 → ℤ =>
      if (fun j => ((2 * n j + 1 : ℤ) : ZMod ℓ)) ∈ planeV a₀ b₀ x
      then oddTheta4Term τ (fun j => (ℓ : ℂ) * Z j) n else 0) ⊆ Set.range (mapIndex M) := by
    intro n hn
    by_contra hnot
    exact hn (if_neg fun hmem => hnot (mapIndex_surj_of_mem_planeV hodd hMtM hMMt hrows hker hmem))
  have hmem : ∀ m : Fin 4 → ℤ,
      (fun j => ((2 * mapIndex M m j + 1 : ℤ) : ZMod ℓ)) ∈ planeV a₀ b₀ x := fun m => by
    rw [mem_planeV_iff_exists_mulVec hMtM hrows hker]
    exact ⟨fun i => 2 * m i + 1, funext fun j => mapIndex_mulVec hodd hMtM m j⟩
  have hreindex : (∑' n : Fin 4 → ℤ,
        if (fun j => ((2 * n j + 1 : ℤ) : ZMod ℓ)) ∈ planeV a₀ b₀ x
        then oddTheta4Term τ (fun j => (ℓ : ℂ) * Z j) n else 0) =
      ∑' m : Fin 4 → ℤ, oddTheta4Term τ (fun j => (ℓ : ℂ) * Z j) (mapIndex M m) := by
    rw [← hinj.tsum_eq hsupp]
    exact tsum_congr fun m => if_pos (hmem m)
  have hℓτ : 0 < ((ℓ : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (Nat.cast_pos.mpr (Fact.out : ℓ.Prime).pos) hτ
  rw [hreindex, tsum_congr (oddTheta4Term_mapIndex hodd hMtM hMMt τ Z), tsum_mul_left,
    ← oddTheta4_eq_tsum hℓτ, oddTheta4, mul_assoc]

/-- **Corollary**: The plane sum vanishes whenever `(M Z)_i ∈ (1/ℓ)ℤ + τℤ` for some `i`. -/
theorem plane_sum_eq_zero_of_M_mulVec_lattice {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (x : ZMod ℓ)
    {u_int v_int : Fin 4 → ℤ}
    (hu : ∀ i, (u_int i : ZMod ℓ) = uVec a₀ b₀ x i)
    (hv : ∀ i, (v_int i : ZMod ℓ) = vVec a₀ b₀ x i)
    {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (hMMt : M * Mᵀ = (ℓ : ℤ) • 1)
    (hrows : ∀ i : Fin 4, (fun j => (M i j : ZMod ℓ)) ∈ planeV a₀ b₀ x)
    (hker : ∀ z : Fin 4 → ZMod ℓ, (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x)
    {τ : ℂ} (hτ : 0 < τ.im) (Z : Fin 4 → ℂ)
    (hlat : ∃ i : Fin 4, ∃ a b : ℤ,
      (ℓ : ℂ) * (∑ j : Fin 4, (M i j : ℂ) * Z j) = (a : ℂ) + (b : ℂ) * ((ℓ : ℂ) * τ)) :
    ∑ j ∈ Finset.range ℓ, ∑ k ∈ Finset.range ℓ,
      ((-1 : ℂ) ^ (∑ i : Fin 4, ((j : ℤ) * u_int i + (k : ℤ) * v_int i))) *
        oddTheta4 τ (fun i => (ℓ : ℂ) * Z i + (((j : ℤ) * u_int i + (k : ℤ) * v_int i : ℤ) : ℂ) / (ℓ : ℂ)) = 0 := by
  rw [plane_sum_oddTheta4_factor hodd hab x hu hv hMtM hMMt hrows hker hτ Z]
  rcases hlat with ⟨i, a, b, hi⟩
  have hzero : ∏ k : Fin 4, oddTheta1 ((ℓ : ℂ) * τ) ((ℓ : ℂ) * ∑ j : Fin 4, (M k j : ℂ) * Z j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact oddTheta1_eq_zero_of_lattice _ a b)
  rw [hzero, mul_zero]

end LHalf2.ThetaUniformization
