import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Invariant Polynomial `invPolyF`, Coefficient Bound & CRT Uniqueness (Section 21, Part 2)

Formalizes the invariant polynomial `F(Y, Z) = ∏_i (Y - (m_i · Z)^2)`, its Cauchy–Schwarz
coefficient bound `(1 + 4ℓ)^4`, and CRT uniqueness across auxiliary primes (`polyF_crt_unique`,
`invPolyF_crt_unique`) from Section 21 of `papers/2612.03048v1.txt` (lines 2536–2554).
-/

namespace LHalf2

open scoped Matrix

/-- The invariant univariate-in-`Y` polynomial `F(Y, z) = ∏_i (Y - (m_i · z)^2)`. -/
noncomputable def invPolyF {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) ℤ)
    (z : Fin 4 → R) : Polynomial R :=
  ∏ i : Fin 4, (Polynomial.X - Polynomial.C ((∑ j : Fin 4, (M i j : R) * z j) ^ 2))

lemma invPolyF_map {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) ℤ) (z : Fin 4 → ℤ) :
    (invPolyF M z).map (Int.castRingHom R) = invPolyF M (fun j => (z j : R)) := by
  unfold invPolyF
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  simp [Int.cast_pow, Int.cast_sum, Int.cast_mul]

/-- Cauchy–Schwarz bound on the 1-norm of each row of `M`: `(∑_j |M i j|)^2 ≤ 4 * ℓ`. -/
theorem row_l1_sq_le {ℓ : ℕ} {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMMt : M * Mᵀ = (ℓ : ℤ) • 1) (i : Fin 4) :
    (∑ j : Fin 4, |M i j|) ^ 2 ≤ 4 * (ℓ : ℤ) := by
  have hsq : ∑ j : Fin 4, (M i j) ^ 2 = (ℓ : ℤ) := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congrFun (congrFun hMMt i) i
  rw [← hsq, Fin.sum_univ_four, Fin.sum_univ_four]
  have hcs : ∀ a b c d : ℤ, (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := fun a b c d => by
    have : 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + b + c + d) ^ 2 =
        (a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 + (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2 := by ring
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
      sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
  simpa [sq_abs] using hcs |M i 0| |M i 1| |M i 2| |M i 3|

private lemma poly_l1_mul_X_sub_C (P : Polynomial ℤ) (a : ℤ) (d : ℕ)
    (hdeg : ∀ k, d < k → P.coeff k = 0) :
    ∑ k ∈ Finset.range (d + 2), |(P * (Polynomial.X - Polynomial.C a)).coeff k| ≤
      (1 + |a|) * ∑ k ∈ Finset.range (d + 1), |P.coeff k| := by
  have h0 : |(P * (Polynomial.X - Polynomial.C a)).coeff 0| = |a| * |P.coeff 0| := by
    have hX0 : (P * Polynomial.X).coeff 0 = 0 := by simp [Polynomial.coeff_zero_eq_eval_zero]
    rw [mul_sub, Polynomial.coeff_sub, hX0, Polynomial.coeff_mul_C,
      zero_sub, abs_neg, abs_mul, mul_comm]
  have hsucc : ∀ k, |(P * (Polynomial.X - Polynomial.C a)).coeff (k + 1)| ≤
      |P.coeff k| + |a| * |P.coeff (k + 1)| := fun k => by
    rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    calc |P.coeff k - P.coeff (k + 1) * a|
        ≤ |P.coeff k| + |P.coeff (k + 1) * a| := abs_sub _ _
      _ = |P.coeff k| + |a| * |P.coeff (k + 1)| := by rw [abs_mul, mul_comm]
  rw [Finset.sum_range_succ', h0]
  have hsum : ∑ k ∈ Finset.range (d + 1), |(P * (Polynomial.X - Polynomial.C a)).coeff (k + 1)| ≤
      (∑ k ∈ Finset.range (d + 1), |P.coeff k|) +
        |a| * ∑ k ∈ Finset.range (d + 1), |P.coeff (k + 1)| := by
    have h1 : ∑ k ∈ Finset.range (d + 1), |(P * (Polynomial.X - Polynomial.C a)).coeff (k + 1)| ≤
        ∑ k ∈ Finset.range (d + 1), (|P.coeff k| + |a| * |P.coeff (k + 1)|) :=
      Finset.sum_le_sum fun k _ => hsucc k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    exact h1
  have hshift : (∑ k ∈ Finset.range (d + 1), |P.coeff (k + 1)|) + |P.coeff 0| =
      ∑ k ∈ Finset.range (d + 1), |P.coeff k| := by
    rw [← Finset.sum_range_succ' (fun k => |P.coeff k|) (d + 1), Finset.sum_range_succ,
      hdeg (d + 1) (Nat.lt_succ_self d), abs_zero, add_zero]
  have h2 := add_le_add hsum (le_refl (|a| * |P.coeff 0|))
  have hrhs : ((∑ k ∈ Finset.range (d + 1), |P.coeff k|) +
        |a| * ∑ k ∈ Finset.range (d + 1), |P.coeff (k + 1)|) + |a| * |P.coeff 0| =
      (1 + |a|) * ∑ k ∈ Finset.range (d + 1), |P.coeff k| := by
    rw [← hshift]; ring
  rw [hrhs] at h2
  exact h2

private lemma prod_X_sub_C_coeff_abs_le {ι : Type*} (s : Finset ι) (a : ι → ℤ) (C₀ : ℤ)
    (hC₀ : 0 ≤ C₀) (ha : ∀ i ∈ s, |a i| ≤ C₀) :
    (∀ k, s.card < k → (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))).coeff k = 0) ∧
    ∑ k ∈ Finset.range (s.card + 1), |(∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))).coeff k| ≤
      (1 + C₀) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun k hk => ?_, by simp⟩
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    exact if_neg (by simp at hk; omega)
  | @insert x s hx ih =>
    have ⟨hdeg, hl1⟩ := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx]
    generalize (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))) = P at hdeg hl1 ⊢
    have hcomm : (Polynomial.X - Polynomial.C (a x)) * P = P * (Polynomial.X - Polynomial.C (a x)) :=
      mul_comm _ _
    rw [hcomm]
    refine ⟨fun k hk => ?_, ?_⟩
    · cases k with
      | zero => omega
      | succ k =>
        rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
          hdeg k (by omega), hdeg (k + 1) (by omega), zero_mul, sub_zero]
    · have h1 := poly_l1_mul_X_sub_C P (a x) s.card hdeg
      have hax : 1 + |a x| ≤ 1 + C₀ := by linarith only [ha x (Finset.mem_insert_self x s)]
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (s.card + 1), |P.coeff k| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hC1 : 0 ≤ 1 + C₀ := by linarith only [hC₀]
      have h2 : (1 + |a x|) * ∑ k ∈ Finset.range (s.card + 1), |P.coeff k| ≤
          (1 + C₀) * (1 + C₀) ^ s.card := mul_le_mul hax hl1 hsum_nn hC1
      rw [← pow_succ'] at h2
      exact le_trans h1 h2

/-- Every integer coefficient of `invPolyF M z` (for `‖z‖_∞ ≤ 1`) has absolute value `≤ (1 + 4ℓ)^4`. -/
theorem invPolyF_coeff_abs_le {ℓ : ℕ} {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMMt : M * Mᵀ = (ℓ : ℤ) • 1) {z : Fin 4 → ℤ} (hz : ∀ j : Fin 4, |z j| ≤ 1) (k : ℕ) :
    |(invPolyF M z).coeff k| ≤ (1 + 4 * (ℓ : ℤ)) ^ 4 := by
  have ha : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      |(∑ j : Fin 4, M i j * z j) ^ 2| ≤ 4 * (ℓ : ℤ) := fun i _ => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have hlin : |∑ j : Fin 4, M i j * z j| ≤ ∑ j : Fin 4, |M i j| := by
      calc |∑ j : Fin 4, M i j * z j|
          ≤ ∑ j : Fin 4, |M i j * z j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin 4, |M i j| * |z j| := by simp [abs_mul]
        _ ≤ ∑ j : Fin 4, |M i j| * 1 :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
        _ = ∑ j : Fin 4, |M i j| := by simp
    have hsq : (∑ j : Fin 4, M i j * z j) ^ 2 ≤ (∑ j : Fin 4, |M i j|) ^ 2 := by
      rw [← sq_abs (∑ j : Fin 4, M i j * z j)]
      exact pow_le_pow_left₀ (abs_nonneg _) hlin 2
    exact le_trans hsq (row_l1_sq_le hMMt i)
  have ⟨hdeg, hl1⟩ := prod_X_sub_C_coeff_abs_le Finset.univ
    (fun i => (∑ j : Fin 4, M i j * z j) ^ 2) (4 * (ℓ : ℤ)) (by positivity) ha
  simp only [Finset.card_univ, Fintype.card_fin] at hdeg hl1
  by_cases hk : k < 5
  · have hmem : k ∈ Finset.range 5 := Finset.mem_range.mpr hk
    have hle : |(invPolyF M z).coeff k| ≤
        ∑ m ∈ Finset.range 5, |(invPolyF M z).coeff m| :=
      Finset.single_le_sum (f := fun m => |(invPolyF M z).coeff m|)
        (fun m _ => abs_nonneg _) hmem
    exact le_trans hle hl1
  · have h0 : (invPolyF M z).coeff k = 0 := hdeg k (by omega)
    rw [h0, abs_zero]
    positivity

private lemma coprime_finset_prod {p : ℕ} (s : Finset ℕ) (h : ∀ r ∈ s, Nat.Coprime p r) :
    Nat.Coprime p (∏ r ∈ s, r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q t hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self q t)).mul_right
      (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

private lemma prod_primes_dvd {n : ℕ} (S : Finset ℕ) (hprime : ∀ r ∈ S, r.Prime)
    (hdvd : ∀ r ∈ S, r ∣ n) : (∏ r ∈ S, r) ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hprime p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ r ∈ s, r) :=
      coprime_finset_prod s fun r hr =>
        (Nat.coprime_primes hp_prime (hprime r (Finset.mem_insert_of_mem hr))).mpr
          (fun h => hp (h ▸ hr))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s))
      (ih (fun r hr => hprime r (Finset.mem_insert_of_mem hr))
          (fun r hr => hdvd r (Finset.mem_insert_of_mem hr)))

/-- CRT uniqueness for integers: bounded integers agreeing modulo primes with product `> 2B` are equal. -/
theorem int_eq_of_mod_primes {B : ℕ} {a b : ℤ} (ha : |a| ≤ B) (hb : |b| ≤ B)
    {S : Finset ℕ} (hprime : ∀ r ∈ S, r.Prime) (hprod : 2 * B < ∏ r ∈ S, r)
    (hmod : ∀ r ∈ S, (a : ZMod r) = (b : ZMod r)) : a = b := by
  have hdvd : ∀ r ∈ S, r ∣ (a - b).natAbs := fun r hr => by
    have h0 : ((a - b : ℤ) : ZMod r) = 0 := by rw [Int.cast_sub, hmod r hr, sub_self]
    have hzdvd : (r : ℤ) ∣ a - b := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) r).mp h0
    exact Int.natCast_dvd.mp hzdvd
  have hprod_dvd : (∏ r ∈ S, r) ∣ (a - b).natAbs := prod_primes_dvd S hprime hdvd
  have ⟨ha1, ha2⟩ := abs_le.mp ha
  have ⟨hb1, hb2⟩ := abs_le.mp hb
  have hlt : (a - b).natAbs < ∏ r ∈ S, r := by omega
  have hzero : (a - b).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hprod_dvd hlt
  omega

/-- **CRT Uniqueness for `F(Y, Z)` (Section 21):** Two integer polynomials with coefficients
bounded by `B` that agree modulo all primes in `S` (with `∏_{r ∈ S} r > 2 B`) are identical. -/
theorem polyF_crt_unique {B : ℕ} {P Q : Polynomial ℤ}
    (hP : ∀ k, |P.coeff k| ≤ B) (hQ : ∀ k, |Q.coeff k| ≤ B)
    {S : Finset ℕ} (hprime : ∀ r ∈ S, r.Prime) (hprod : 2 * B < ∏ r ∈ S, r)
    (hmod : ∀ r ∈ S, P.map (Int.castRingHom (ZMod r)) = Q.map (Int.castRingHom (ZMod r))) :
    P = Q := by
  ext k
  refine int_eq_of_mod_primes (hP k) (hQ k) hprime hprod fun r hr => ?_
  have h := congrArg (fun f => Polynomial.coeff f k) (hmod r hr)
  simpa [Polynomial.coeff_map] using h

/-- Corollary: `invPolyF M z` is uniquely determined by its reductions modulo primes with
product `> 2 * (1 + 4 * ℓ)^4`. -/
theorem invPolyF_crt_unique {ℓ : ℕ} {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℤ}
    (hM₁ : M₁ * M₁ᵀ = (ℓ : ℤ) • 1) (hM₂ : M₂ * M₂ᵀ = (ℓ : ℤ) • 1)
    {z : Fin 4 → ℤ} (hz : ∀ j : Fin 4, |z j| ≤ 1)
    {S : Finset ℕ} (hprime : ∀ r ∈ S, r.Prime)
    (hprod : 2 * (1 + 4 * ℓ) ^ 4 < ∏ r ∈ S, r)
    (hmod : ∀ r ∈ S,
      invPolyF M₁ (fun j => (z j : ZMod r)) = invPolyF M₂ (fun j => (z j : ZMod r))) :
    invPolyF M₁ z = invPolyF M₂ z := by
  refine polyF_crt_unique (B := (1 + 4 * ℓ) ^ 4)
    (fun k => by push_cast; exact invPolyF_coeff_abs_le hM₁ hz k)
    (fun k => by push_cast; exact invPolyF_coeff_abs_le hM₂ hz k)
    hprime hprod fun r hr => ?_
  rw [invPolyF_map, invPolyF_map]
  exact hmod r hr

end LHalf2
