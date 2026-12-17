import LHalf2.HyperplaneRecovery_P1
import LHalf2.HyperplaneRecovery_P2
import LHalf2.MinkowskiLattice
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Substitution `Z = u(X)` mod `ℓ` & Unique Recovery of `x` (Section 21, Part 3)

Formalizes the third part of Section 21 of `papers/2612.03048v1.txt` (lines 2555–2565):
- `d₂ ∉ planeV x`, hence `s := (M mod ℓ) *ᵥ d₂ ≠ 0`,
- `(M mod ℓ) *ᵥ uVec X₀ = (X₀ - x) • s`,
- `invPolyF_uVec_eq` and `invPolyF_uVec_eq_X_pow_four_iff`,
- The polynomial-in-`X` coefficients `F_u_coeff` of `F(Y, u(X))`, explicit formula for the lowest
  nonvanishing coefficient `[Y^{4-h}] F(Y, u(X)) = (-1)^h (X - x)^{2h} ∏_{s_i ≠ 0} s_i^2`,
- Unique recovery of `x` (`recover_x_unique`): the common roots of `{F_u_coeff k | k : Fin 4}` are
  exclusively `{x}`, and the monic gcd of `X^ℓ - X` with `{F_u_coeff k}` equals `X - C x`.
-/

namespace LHalf2

open scoped Matrix

/-! ## Part 3a: Kernel Reduction and Substitution `Z = u(X)` -/

/-- The dual basis vector `d₂` does not lie in the isotropic plane `planeV x`. -/
theorem d₂_not_mem_planeV {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (x : ZMod ℓ) :
    d₂ a₀ b₀ ∉ planeV a₀ b₀ x := by
  intro hmem
  have hv : vVec a₀ b₀ x ∈ planeV a₀ b₀ x := Submodule.subset_span (by simp)
  have hdot0 : d₂ a₀ b₀ ⬝ᵥ vVec a₀ b₀ x = 0 :=
    (planeV_self_orthogonal hodd hab x _).mp hmem _ hv
  have hdot1 : d₂ a₀ b₀ ⬝ᵥ vVec a₀ b₀ x = 1 := by
    simp only [vVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (d₂ a₀ b₀) (e₂ a₀ b₀), dot_e₂_d₂ hodd hab,
      dotProduct_comm (d₂ a₀ b₀) (d₁ a₀ b₀), dot_d₁_d₂]
    ring
  exact one_ne_zero (hdot1.symm.trans hdot0)

/-- The image `s := (M mod ℓ) *ᵥ d₂` is nonzero. -/
theorem mulVec_d₂_ne_zero {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (x : ZMod ℓ)
    {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hker : ∀ z : Fin 4 → ZMod ℓ,
      (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x) :
    (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec (d₂ a₀ b₀) ≠ 0 :=
  fun h0 => d₂_not_mem_planeV hodd hab x ((hker (d₂ a₀ b₀)).mp h0)

/-- `(M mod ℓ) *ᵥ uVec X₀ = (X₀ - x) • ((M mod ℓ) *ᵥ d₂)` for every `X₀ : ZMod ℓ`. -/
theorem mulVec_uVec_eq {ℓ : ℕ} {a₀ b₀ : ZMod ℓ} (x X₀ : ZMod ℓ)
    {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hker : ∀ z : Fin 4 → ZMod ℓ,
      (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x) :
    (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec (uVec a₀ b₀ X₀) =
      (X₀ - x) • (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec (d₂ a₀ b₀) := by
  set Mℓ := M.map (Int.cast : ℤ → ZMod ℓ)
  have hu : uVec a₀ b₀ X₀ = uVec a₀ b₀ x + (X₀ - x) • d₂ a₀ b₀ := by
    ext j; simp only [uVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hu0 : Mℓ.mulVec (uVec a₀ b₀ x) = 0 :=
    (hker _).mpr (Submodule.subset_span (by simp))
  rw [hu, Matrix.mulVec_add, hu0, zero_add, Matrix.mulVec_smul]

/-- Explicit factorization of `invPolyF M (uVec X₀)` over `ZMod ℓ`. -/
theorem invPolyF_uVec_eq {ℓ : ℕ} {a₀ b₀ : ZMod ℓ} (x X₀ : ZMod ℓ)
    {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hker : ∀ z : Fin 4 → ZMod ℓ,
      (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x) :
    invPolyF M (uVec a₀ b₀ X₀) =
      ∏ i : Fin 4, (Polynomial.X -
        Polynomial.C (((X₀ - x) * (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec (d₂ a₀ b₀) i) ^ 2)) := by
  unfold invPolyF
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := congrFun (mulVec_uVec_eq x X₀ hker) i
  have hsum : ∑ j : Fin 4, (M i j : ZMod ℓ) * uVec a₀ b₀ X₀ j =
      (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec (uVec a₀ b₀ X₀) i := by
    simp [Matrix.mulVec, dotProduct]
  rw [hsum, hi, Pi.smul_apply, smul_eq_mul]

private lemma prod_factor_eq_X_pow_four_iff {ℓ : ℕ} [Fact ℓ.Prime] {x X₀ : ZMod ℓ}
    {s : Fin 4 → ZMod ℓ} (hs : s ≠ 0) :
    (∏ i : Fin 4, (Polynomial.X - Polynomial.C (((X₀ - x) * s i) ^ 2))) = Polynomial.X ^ 4 ↔
      X₀ = x := by
  constructor
  · intro hEq
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hs
    set a : ZMod ℓ := ((X₀ - x) * s i₀) ^ 2
    have heval := congrArg (Polynomial.eval a) hEq
    rw [Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_X] at heval
    have hzero : ∏ i : Fin 4, (Polynomial.X - Polynomial.C (((X₀ - x) * s i) ^ 2)).eval a = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [a])
    rw [hzero] at heval
    have ha0 : a = 0 := eq_zero_of_pow_eq_zero heval.symm
    have hmul0 : (X₀ - x) * s i₀ = 0 := eq_zero_of_pow_eq_zero ha0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hi₀)
  · intro hX
    subst hX
    simp

/-- `invPolyF M (uVec X₀) = Y^4` if and only if `X₀ = x`. -/
theorem invPolyF_uVec_eq_X_pow_four_iff {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (x X₀ : ZMod ℓ)
    {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hker : ∀ z : Fin 4 → ZMod ℓ,
      (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x) :
    invPolyF M (uVec a₀ b₀ X₀) = Polynomial.X ^ 4 ↔ X₀ = x := by
  rw [invPolyF_uVec_eq x X₀ hker]
  exact prod_factor_eq_X_pow_four_iff (mulVec_d₂_ne_zero hodd hab x hker)

/-! ## Part 3b: Polynomial-in-`X` Form and Monic GCD Recovery of `X - x` -/

/-- The bivariate polynomial `F(Y, u(X)) ∈ (ZMod ℓ)[X][Y]`. -/
noncomputable def F_u_poly {ℓ : ℕ} (x : ZMod ℓ) (s : Fin 4 → ZMod ℓ) :
    Polynomial (Polynomial (ZMod ℓ)) :=
  ∏ i : Fin 4,
    (Polynomial.X - Polynomial.C (((Polynomial.X - Polynomial.C x) * Polynomial.C (s i)) ^ 2))

/-- The `Y^k` nonleading coefficient (`k : Fin 4`) of `F(Y, u(X))` as a polynomial in `X`. -/
noncomputable def F_u_coeff {ℓ : ℕ} (x : ZMod ℓ) (s : Fin 4 → ZMod ℓ) (k : Fin 4) :
    Polynomial (ZMod ℓ) :=
  (F_u_poly x s).coeff k.1

/-- Monic gcd of `X^ℓ - X` with all four nonleading coefficients `F_u_coeff x s k`. -/
noncomputable def recoverGcd {ℓ : ℕ} [Fact ℓ.Prime] (x : ZMod ℓ) (s : Fin 4 → ZMod ℓ) :
    Polynomial (ZMod ℓ) :=
  gcd (Polynomial.X ^ ℓ - Polynomial.X) (Finset.univ.gcd (F_u_coeff x s))

private lemma F_u_poly_monic {ℓ : ℕ} [Fact ℓ.Prime] (x : ZMod ℓ) (s : Fin 4 → ZMod ℓ) :
    (F_u_poly x s).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

private lemma F_u_poly_natDegree {ℓ : ℕ} [Fact ℓ.Prime] (x : ZMod ℓ) (s : Fin 4 → ZMod ℓ) :
    (F_u_poly x s).natDegree = 4 := by
  rw [F_u_poly, Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

private lemma F_u_poly_map_eval {ℓ : ℕ} (x X₀ : ZMod ℓ) (s : Fin 4 → ZMod ℓ) :
    (F_u_poly x s).map (Polynomial.evalRingHom X₀) =
      ∏ i : Fin 4, (Polynomial.X - Polynomial.C (((X₀ - x) * s i) ^ 2)) := by
  simp [F_u_poly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

/-- Common roots of `{F_u_coeff x s k | k : Fin 4}` in `ZMod ℓ` are exclusively `{x}`. -/
theorem F_u_coeff_common_roots {ℓ : ℕ} [Fact ℓ.Prime] {x : ZMod ℓ} {s : Fin 4 → ZMod ℓ}
    (hs : s ≠ 0) (X₀ : ZMod ℓ) :
    (∀ k : Fin 4, (F_u_coeff x s k).eval X₀ = 0) ↔ X₀ = x := by
  rw [← prod_factor_eq_X_pow_four_iff hs, ← F_u_poly_map_eval]
  have hdeg : (F_u_poly x s).natDegree = 4 := F_u_poly_natDegree x s
  have hlead : (F_u_poly x s).coeff 4 = 1 := by
    rw [← hdeg]; exact (F_u_poly_monic x s).leadingCoeff
  constructor
  · intro hall
    ext k
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_X_pow]
    by_cases hk4 : k < 4
    · rw [if_neg (by omega)]
      exact hall ⟨k, hk4⟩
    · by_cases hkeq : k = 4
      · subst hkeq; rw [if_pos rfl, hlead, Polynomial.eval_one]
      · rw [if_neg hkeq,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (F_u_poly x s).natDegree < k),
          Polynomial.eval_zero]
  · intro hEq k
    have h := congrArg (fun p => p.coeff k.1) hEq
    dsimp only at h
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_X_pow,
      if_neg (by omega)] at h
    exact h

/-- Explicit formula (p. 34) for the lowest nonvanishing coefficient `[Y^{4-h}] F(Y, u(X))`. -/
theorem F_u_lowest_coeff {ℓ : ℕ} {x : ZMod ℓ} {s : Fin 4 → ZMod ℓ} (hs : s ≠ 0) :
    let S := Finset.univ.filter (fun i : Fin 4 => s i ≠ 0)
    let h := S.card
    ∃ hk : 4 - h < 4,
      F_u_coeff x s ⟨4 - h, hk⟩ =
        (-1 : Polynomial (ZMod ℓ)) ^ h * (Polynomial.X - Polynomial.C x) ^ (2 * h) *
          Polynomial.C (∏ i ∈ S, (s i) ^ 2) := by
  classical
  intro S h
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hs
  have hh_pos : 0 < h := Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hh_le : h ≤ 4 := by
    simpa using Finset.card_le_univ S
  refine ⟨by omega, ?_⟩
  set Sc := Finset.univ.filter (fun i : Fin 4 => ¬ s i ≠ 0)
  have hcard_sum : h + Sc.card = 4 := by
    simpa [h, S, Sc] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 4))) (p := fun i => s i ≠ 0)
  have hSc_card : Sc.card = 4 - h := by omega
  set Q : Polynomial (Polynomial (ZMod ℓ)) :=
    ∏ i ∈ S,
      (Polynomial.X - Polynomial.C (((Polynomial.X - Polynomial.C x) * Polynomial.C (s i)) ^ 2))
  have hsplit : F_u_poly x s = Polynomial.X ^ (4 - h) * Q := by
    unfold F_u_poly
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin 4 => s i ≠ 0), mul_comm]
    congr 1
    have hzero : ∀ i ∈ Sc,
        (Polynomial.X - Polynomial.C (((Polynomial.X - Polynomial.C x) * Polynomial.C (s i)) ^ 2)) =
          (Polynomial.X : Polynomial (Polynomial (ZMod ℓ))) := fun i hi => by
      have hsi : s i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
      simp [hsi]
    rw [Finset.prod_congr rfl hzero, Finset.prod_const, hSc_card]
  rw [F_u_coeff, hsplit, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  have hterm : ∀ i ∈ S,
      (Polynomial.X - Polynomial.C (((Polynomial.X - Polynomial.C x) * Polynomial.C (s i)) ^ 2)).eval 0 =
        ((-1 : Polynomial (ZMod ℓ)) * (Polynomial.X - Polynomial.C x) ^ 2) *
          Polynomial.C ((s i) ^ 2) := fun i _ => by
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
      mul_pow, ← map_pow]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, ← map_prod, ← pow_mul]

private lemma not_sq_dvd_X_pow_prime_sub_X {ℓ : ℕ} [Fact ℓ.Prime] (x : ZMod ℓ) :
    ¬ (Polynomial.X - Polynomial.C x) ^ 2 ∣ (Polynomial.X ^ ℓ - Polynomial.X : Polynomial (ZMod ℓ)) := by
  rintro ⟨q, hq⟩
  have hderiv := congrArg (fun p => (Polynomial.derivative p).eval x) hq
  dsimp only at hderiv
  have hlhs : (Polynomial.derivative (Polynomial.X ^ ℓ - Polynomial.X : Polynomial (ZMod ℓ))).eval x = -1 := by
    simp [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X]
  have hrhs : (Polynomial.derivative ((Polynomial.X - Polynomial.C x) ^ 2 * q)).eval x = 0 := by
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C]
  rw [hlhs, hrhs] at hderiv
  exact neg_ne_zero.mpr one_ne_zero hderiv

/-- **Unique Recovery of `x` (Section 21):** For `M` with `ker(M mod ℓ) = planeV x` and
`s = (M mod ℓ) *ᵥ d₂`:
1. The common roots of `{F_u_coeff x s k | k : Fin 4}` in `ZMod ℓ` are exclusively `{x}`,
2. The monic gcd of `X^ℓ - X` with `{F_u_coeff x s k}` equals `X - C x`. -/
theorem recover_x_unique {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (x : ZMod ℓ)
    {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hker : ∀ z : Fin 4 → ZMod ℓ,
      (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x) :
    let s := (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec (d₂ a₀ b₀)
    (∀ X₀ : ZMod ℓ, (∀ k : Fin 4, (F_u_coeff x s k).eval X₀ = 0) ↔ X₀ = x) ∧
    recoverGcd x s = Polynomial.X - Polynomial.C x := by
  classical
  intro s
  have hs : s ≠ 0 := mulVec_d₂_ne_zero hodd hab x hker
  refine ⟨fun X₀ => F_u_coeff_common_roots hs X₀, ?_⟩
  set g := recoverGcd x s
  have hXsub_dvd_F : Polynomial.X - Polynomial.C x ∣ Finset.univ.gcd (F_u_coeff x s) := by
    refine Finset.dvd_gcd fun k _ => ?_
    rw [Polynomial.dvd_iff_isRoot]
    exact (F_u_coeff_common_roots hs x).mpr rfl k
  have hXsub_dvd_pow : Polynomial.X - Polynomial.C x ∣ (Polynomial.X ^ ℓ - Polynomial.X : Polynomial (ZMod ℓ)) := by
    rw [Polynomial.dvd_iff_isRoot]
    simp [Polynomial.IsRoot, ZMod.pow_card]
  have hXsub_dvd_g : Polynomial.X - Polynomial.C x ∣ g :=
    dvd_gcd hXsub_dvd_pow hXsub_dvd_F
  set S := Finset.univ.filter (fun i : Fin 4 => s i ≠ 0)
  set h := S.card
  obtain ⟨hk, hlow⟩ := F_u_lowest_coeff (x := x) hs
  have hg_dvd_low : g ∣ F_u_coeff x s ⟨4 - h, hk⟩ :=
    dvd_trans (gcd_dvd_right _ _) (Finset.gcd_dvd (Finset.mem_univ _))
  set c₀ : ZMod ℓ := (-1 : ZMod ℓ) ^ h * ∏ i ∈ S, (s i) ^ 2
  have hc_ne : c₀ ≠ 0 := mul_ne_zero (pow_ne_zero h (neg_ne_zero.mpr one_ne_zero))
    (Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero 2 (Finset.mem_filter.mp hi).2)
  have hg_dvd_pow : g ∣ (Polynomial.X - Polynomial.C x) ^ (2 * h) := by
    rw [hlow] at hg_dvd_low
    rcases hg_dvd_low with ⟨q, hq⟩
    have hlow_eq : (-1 : Polynomial (ZMod ℓ)) ^ h * (Polynomial.X - Polynomial.C x) ^ (2 * h) *
        Polynomial.C (∏ i ∈ S, (s i) ^ 2) =
        Polynomial.C c₀ * (Polynomial.X - Polynomial.C x) ^ (2 * h) := by
      simp only [c₀, map_mul, map_pow, map_neg, map_one]; ring
    rw [hlow_eq] at hq
    refine ⟨q * Polynomial.C c₀⁻¹, ?_⟩
    calc (Polynomial.X - Polynomial.C x) ^ (2 * h)
        = Polynomial.C c₀⁻¹ * (Polynomial.C c₀ * (Polynomial.X - Polynomial.C x) ^ (2 * h)) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
      _ = Polynomial.C c₀⁻¹ * (g * q) := by rw [hq]
      _ = g * (q * Polynomial.C c₀⁻¹) := by ring
  obtain ⟨m, _, hassoc⟩ := (dvd_prime_pow (Polynomial.prime_X_sub_C x) (2 * h)).mp hg_dvd_pow
  have hm_le : m ≤ 1 := by
    by_contra hgt
    have hsq_dvd_g : (Polynomial.X - Polynomial.C x) ^ 2 ∣ g :=
      dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ m)) hassoc.symm.dvd
    exact not_sq_dvd_X_pow_prime_sub_X x (dvd_trans hsq_dvd_g (gcd_dvd_left _ _))
  have hg_dvd_Xsub : g ∣ Polynomial.X - Polynomial.C x :=
    dvd_trans hassoc.dvd (by simpa using pow_dvd_pow (Polynomial.X - Polynomial.C x) hm_le)
  have hXsub_norm : normalize (Polynomial.X - Polynomial.C x) = Polynomial.X - Polynomial.C x := by
    rw [normalize_apply, Polynomial.coe_normUnit, (Polynomial.monic_X_sub_C x).leadingCoeff,
      normUnit_one, Units.val_one, map_one, mul_one]
  have hg_norm : normalize g = g := normalize_gcd _ _
  rw [← hg_norm, ← hXsub_norm]
  exact normalize_eq_normalize hg_dvd_Xsub hXsub_dvd_g

end LHalf2
