import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Minkowski Unimodular Lattice Primitives (Phase 1)

1. Ball volume inequality `vol(B_n(√2)) > 2^n` for `1 ≤ n ≤ 4`,
2. Minkowski's convex body theorem producing a unit vector in any integral unimodular
   lattice of dimension `1 ≤ n ≤ 4`,
3. Householder reflection matrix mapping any unit vector `v` to `e₀ = Pi.single 0 1`.
-/

namespace LHalf2

open MeasureTheory Module
open scoped Matrix

lemma intCast_map_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin p) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map Int.cast * B.map Int.cast := by
  ext i j; simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

lemma intCast_map_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det A).symm

section BallVolume

private lemma ball_vol_real_gt {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    (2 : ℝ) ^ n < Real.sqrt 2 ^ n * (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi0 : (0 : ℝ) ≤ Real.pi := by linarith only [hpi]
  have hsq2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqpi_pos : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr (by linarith only [hpi])
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi0
  interval_cases n
  · simp only [Nat.cast_one, pow_one]
    rw [Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
    have hdiv : Real.sqrt Real.pi / (1 / 2 * Real.sqrt Real.pi) = 2 := by
      field_simp [hsqpi_pos.ne']
    rw [hdiv]; linarith only [hsq2]
  · have hG : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
      rw [show (2 : ℝ) / 2 + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; simp
    simp only [Nat.cast_ofNat, hG, div_one, hsq2_sq, hsqpi_sq]
    linarith only [hpi]
  · simp only [Nat.cast_ofNat]
    have hG : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
      rw [Real.Gamma_add_one (by norm_num : (3 : ℝ) / 2 ≠ 0),
        show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]; ring
    rw [hG, show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, hsq2_sq,
      show Real.sqrt Real.pi ^ 3 = Real.sqrt Real.pi ^ 2 * Real.sqrt Real.pi by ring, hsqpi_sq]
    have hdiv : Real.pi * Real.sqrt Real.pi / (3 / 4 * Real.sqrt Real.pi) = 4 / 3 * Real.pi := by
      field_simp [hsqpi_pos.ne']
    rw [hdiv]; nlinarith [hsq2, hpi]
  · have hG : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
      rw [show (4 : ℝ) / 2 + 1 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    simp only [Nat.cast_ofNat, hG]
    rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hsq2_sq,
      show Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 by ring, hsqpi_sq]
    nlinarith [hpi]

lemma volume_ball_sqrt_two_gt {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    (2 : ENNReal) ^ n < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt 2)) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [EuclideanSpace.volume_ball, Fintype.card_fin]
  have hr := ball_vol_real_gt hn1 hn4
  have hpos : 0 < Real.sqrt 2 ^ n * (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) :=
    lt_trans (by positivity) hr
  have h2 : (2 : ENNReal) ^ n = ENNReal.ofReal ((2 : ℝ) ^ n) := by
    rw [ENNReal.ofReal_pow (by norm_num)]; simp
  rw [h2, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hr

end BallVolume

section MinkowskiUnitVector

/-- Any integral unimodular lattice of dimension `1 ≤ n ≤ 4` contains a unit vector. -/
lemma exists_unit_vec_of_unimodular {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    (B : Matrix (Fin n) (Fin n) ℝ) (hdet : |B.det| = 1)
    (G : Matrix (Fin n) (Fin n) ℤ) (hG : B * Bᵀ = G.map (Int.cast : ℤ → ℝ)) :
    ∃ c : Fin n → ℤ, (B.vecMul (fun i => (c i : ℝ))) ⬝ᵥ (B.vecMul (fun i => (c i : ℝ))) = 1 := by
  have hdet0 : B.det ≠ 0 := by intro h; simp [h] at hdet
  have hunit : IsUnit Bᵀ.det := isUnit_iff_ne_zero.mpr (by simpa [Matrix.det_transpose] using hdet0)
  let eLin : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofLinear (Matrix.toLin' Bᵀ) (Matrix.toLin' Bᵀ⁻¹)
      (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ hunit, Matrix.toLin'_one])
  let b₀ : Basis (Fin n) ℝ (Fin n → ℝ) := (Pi.basisFun ℝ (Fin n)).map eLin
  have hb₀ : ∀ i, b₀ i = B i := fun i => by
    ext j; simp [b₀, eLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  let b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    b₀.map (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hvol : volume (ZSpan.fundamentalDomain b) = 1 := by
    have hpre : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹'
        ZSpan.fundamentalDomain b = ZSpan.fundamentalDomain b₀ := by
      ext x; simp only [Set.mem_preimage, b, ZSpan.mem_fundamentalDomain, Basis.map_repr]; rfl
    rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      (ZSpan.fundamentalDomain_measurableSet b).nullMeasurableSet, hpre,
      ZSpan.volume_fundamentalDomain]
    have hmat : Matrix.of b₀ = B := by ext i j; exact congrFun (hb₀ i) j
    rw [hmat, hdet, ENNReal.ofReal_one]
  let L : AddSubgroup (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have hcnt : Countable L := by
    have hsurj : Function.Surjective (fun c : Fin n → ℤ =>
        (⟨∑ i, c i • b i, Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : L)) := by
      rintro ⟨v, hv⟩
      rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv with ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    exact hsurj.countable
  have hlt : volume (ZSpan.fundamentalDomain b) *
      2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) <
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt 2)) := by
    rw [hvol, one_mul, finrank_euclideanSpace_fin]
    exact volume_ball_sqrt_two_gt hn1 hn4
  obtain ⟨⟨v, hv⟩, hv0, hv_ball⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure (L := L)
      (ZSpan.isAddFundamentalDomain' b volume)
      (fun x hx => by simpa [Metric.mem_ball, dist_zero_right] using hx)
      (convex_ball 0 (Real.sqrt 2)) hlt
  rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv with ⟨c, hvc⟩
  have hne : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hnorm_lt : ‖v‖ ^ 2 < 2 := by
    rw [Metric.mem_ball, dist_zero_right] at hv_ball
    calc ‖v‖ ^ 2 < Real.sqrt 2 ^ 2 := by nlinarith [norm_nonneg v, Real.sqrt_nonneg 2]
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hv_ofLp : v.ofLp = B.vecMul (fun i => (c i : ℝ)) := by
    ext j; rw [← hvc]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, b, Basis.map_apply, hb₀, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ]; rfl
  have hdot_norm : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hdot_int : v.ofLp ⬝ᵥ v.ofLp = ((∑ i, ∑ j, c i * c j * G i j : ℤ) : ℝ) := by
    rw [hv_ofLp]
    have hcalc : (B.vecMul (fun i => (c i : ℝ))) ⬝ᵥ (B.vecMul (fun i => (c i : ℝ))) =
        ∑ i, ∑ j, (c i : ℝ) * (c j : ℝ) * (B * Bᵀ) i j := by
      simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hcalc, hG]; push_cast; rfl
  set m : ℤ := ∑ i, ∑ j, c i * c j * G i j
  have hm0 : (0 : ℝ) < (m : ℝ) := by
    rw [← hdot_int, hdot_norm]; exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hm2 : (m : ℝ) < 2 := by rw [← hdot_int, hdot_norm]; exact hnorm_lt
  have hm1 : m = 1 := by
    have h1 : (0 : ℤ) < m := Int.cast_pos.mp hm0
    have h2 : m < 2 := by exact_mod_cast hm2
    omega
  exact ⟨c, by rw [← hv_ofLp, hdot_int, hm1, Int.cast_one]⟩

end MinkowskiUnitVector

section Householder

/-- Householder reflection sending a unit vector `v` to `e₀ = Pi.single 0 1`. -/
noncomputable def householder {k : ℕ} (v : Fin (k + 1) → ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  let e₀ : Fin (k + 1) → ℝ := Pi.single 0 1
  if v = e₀ then 1
  else let u := v - e₀; 1 - (2 / (u ⬝ᵥ u)) • Matrix.vecMulVec u u

lemma householder_props {k : ℕ} {v : Fin (k + 1) → ℝ} (hv : v ⬝ᵥ v = 1) :
    let H := householder v
    Hᵀ = H ∧ H * Hᵀ = 1 ∧ |H.det| = 1 ∧ H.mulVec v = Pi.single 0 1 := by
  dsimp only [householder]
  set e₀ : Fin (k + 1) → ℝ := Pi.single 0 1
  by_cases hve : v = e₀
  · simp [hve]
  · simp only [hve, ↓reduceIte]
    set u := v - e₀
    have hu_pos : 0 < u ⬝ᵥ u := by
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp (sub_ne_zero.mpr hve)
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg (u j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hu_ne : u ⬝ᵥ u ≠ 0 := hu_pos.ne'
    have he0 : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀, dotProduct, Pi.single_apply]
    have huv : u ⬝ᵥ u = 2 * (u ⬝ᵥ v) := by
      simp only [u, sub_dotProduct, dotProduct_sub, hv, he0, dotProduct_comm e₀ v]; ring
    set H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      1 - (2 / (u ⬝ᵥ u)) • Matrix.vecMulVec u u
    have hsym : Hᵀ = H := by
      ext i j; simp [H, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm]
    have horth : H * Hᵀ = 1 := by
      rw [hsym]; ext i j
      simp only [H, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      have hsum : ∑ l, u l * (u l * u j) = (u ⬝ᵥ u) * u j := by
        simp only [dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring
      have hexp : ∑ l, ((if i = l then (1 : ℝ) else 0) - 2 / (u ⬝ᵥ u) * (u i * u l)) *
          ((if l = j then 1 else 0) - 2 / (u ⬝ᵥ u) * (u l * u j)) =
          (if i = j then 1 else 0) - 4 / (u ⬝ᵥ u) * (u i * u j) +
          (2 / (u ⬝ᵥ u)) ^ 2 * u i * ∑ l, u l * (u l * u j) := by
        simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite, one_mul, mul_one,
          zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.mul_sum]; ring
      rw [hexp, hsum]; field_simp [hu_ne]; ring
    have hdet : |H.det| = 1 := by
      have hsq : H.det * H.det = 1 := by
        calc H.det * H.det = H.det * Hᵀ.det := by rw [Matrix.det_transpose]
          _ = (H * Hᵀ).det := (Matrix.det_mul H Hᵀ).symm
          _ = 1 := by rw [horth, Matrix.det_one]
      have habs : |H.det| ^ 2 = 1 := by rw [sq_abs]; linear_combination hsq
      nlinarith [abs_nonneg H.det]
    have hmv : H.mulVec v = e₀ := by
      have huv_ne : u ⬝ᵥ v ≠ 0 := by intro h; apply hu_ne; rw [huv, h, mul_zero]
      simp only [H, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      ext i
      have hterm : ((2 / (u ⬝ᵥ u)) • (Matrix.vecMulVec u u).mulVec v) i =
          (2 / (u ⬝ᵥ u)) * (u i * (u ⬝ᵥ v)) := by
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
          Finset.mul_sum, mul_assoc]
      rw [Pi.sub_apply, hterm, huv]; field_simp [huv_ne]; simp only [u, Pi.sub_apply]; ring
    exact ⟨hsym, horth, hdet, hmv⟩

end Householder

end LHalf2
