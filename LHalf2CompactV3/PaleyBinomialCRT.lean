import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Theorem N: Paley-Balanced Zero-Shift Binomial Identity & Eisenstein 48²× CRT Bonus

Formalizes:
1. `binom2 (n : ℤ) := n * (n - 1) / 2`, nonnegativity for all `n : ℤ`, and exact
   positive/negative/unified signed-product identities.
2. `paley_offdiag_binom_sum`: exact off-diagonal binomial sum identity for any symmetric
   zero-diagonal `±1` matrix `A : Fin s → Fin s → ℤ`.
3. `paley_quadratic_spectral_bound` and `paley_spectral_bound`: spectral upper bounds on
   `2 * offDiagSum A x` under `xᵀ A x ≤ λ ‖x‖₂²` and `‖x‖₂² ≤ H`.
4. `eisenstein_crt_quadratic_bonus`: exact `48² = 2304 > 2¹¹` CRT bonus from Eisenstein `A₂`.
-/

namespace LHalf2CompactV3.PaleyBinomialCRT

open scoped BigOperators

/-- Integer binomial coefficient `n(n - 1)/2`, valid for all `n : ℤ`. -/
def binom2 (n : ℤ) : ℤ := n * (n - 1) / 2

/-! ### 1. Signed-Product Binomial Identities -/

theorem two_mul_binom2 (n : ℤ) : 2 * binom2 n = n * (n - 1) := by
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hdvd : (2 : ℤ) ∣ n * (n - 1) := by
    rcases hmod with h0 | h1
    · refine ⟨(n / 2) * (n - 1), ?_⟩; linear_combination (n - 1) * (by omega : n = 2 * (n / 2))
    · refine ⟨n * (n / 2), ?_⟩; linear_combination n * (by omega : n - 1 = 2 * (n / 2))
  exact Int.mul_ediv_cancel' hdvd

theorem binom2_nonneg (n : ℤ) : 0 ≤ binom2 n := by
  have h2 := two_mul_binom2 n
  have hprod : 0 ≤ n * (n - 1) := by
    by_cases h : n ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  omega

theorem signed_prod_pos (x y : ℤ) :
    x * y = binom2 (x + y) - binom2 x - binom2 y := by
  have h2 : 2 * (x * y) = 2 * (binom2 (x + y) - binom2 x - binom2 y) := by
    linear_combination -two_mul_binom2 (x + y) + two_mul_binom2 x + two_mul_binom2 y
  omega

theorem signed_prod_neg (x y : ℤ) :
    x * y = -binom2 (x - y) + binom2 x + binom2 (-y) := by
  have h2 : 2 * (x * y) = 2 * (-binom2 (x - y) + binom2 x + binom2 (-y)) := by
    linear_combination two_mul_binom2 (x - y) - two_mul_binom2 x - two_mul_binom2 (-y)
  omega

theorem signed_prod_unified (a x y : ℤ) (ha : a = 1 ∨ a = -1) :
    a * (x * y) = binom2 (x + a * y) - binom2 x - binom2 (a * y) := by
  rcases ha with rfl | rfl
  · simpa using signed_prod_pos x y
  · have h := signed_prod_neg x y
    rw [show x + (-1 : ℤ) * y = x - y by ring, show (-1 : ℤ) * y = -y by ring]; linarith

/-! ### 2. Paley-Balanced Off-Diagonal Binomial Sum Identity -/

/-- Off-diagonal binomial sum `∑_{i < j} binom2 (x_i + A_{ij} x_j)`. -/
def offDiagSum {s : ℕ} (A : Fin s → Fin s → ℤ) (x : Fin s → ℤ) : ℤ :=
  ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), binom2 (x i + A i j * x j)

private lemma two_mul_sum_lt_eq_sum_all {R : Type*} [CommRing R] {s : ℕ}
    (F : Fin s → Fin s → R) (hsym : ∀ i j, F i j = F j i) (hdiag : ∀ i, F i i = 0) :
    2 * (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j) =
      ∑ i : Fin s, ∑ j : Fin s, F i j := by
  have hsplit : ∀ i j : Fin s,
      F i j = (if i < j then F i j else 0) + (if j < i then F i j else 0) := fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp [hdiag i]
    · simp [h, not_lt_of_gt h]
  have hsum :
      ∑ i : Fin s, ∑ j : Fin s, F i j =
        (∑ i : Fin s, ∑ j : Fin s, if i < j then F i j else 0) +
        (∑ i : Fin s, ∑ j : Fin s, if j < i then F i j else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
  have hswap :
      (∑ i : Fin s, ∑ j : Fin s, if j < i then F i j else 0) =
        ∑ i : Fin s, ∑ j : Fin s, if i < j then F i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym j i]
  have hfilt :
      (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j) =
        ∑ i : Fin s, ∑ j : Fin s, if i < j then F i j else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
  rw [hsum, hswap, ← two_mul, hfilt]

private lemma two_mul_sum_lt_add {R : Type*} [CommRing R] {s : ℕ} (f : Fin s → R) :
    2 * (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), (f i + f j)) =
      2 * (((s : R) - 1) * (∑ i : Fin s, f i)) := by
  let G : Fin s → Fin s → R := fun i j => if i = j then 0 else f i + f j
  have hsym : ∀ i j, G i j = G j i := by
    intro i j; by_cases h : i = j
    · subst h; simp [G]
    · simp [G, h, Ne.symm h, add_comm]
  have hlt :
      (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), (f i + f j)) =
        ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), G i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    simp [G, ne_of_lt (Finset.mem_filter.mp hj).2]
  rw [hlt, two_mul_sum_lt_eq_sum_all G hsym (fun i => by simp [G])]
  have hrow : ∀ i : Fin s,
      (∑ j : Fin s, G i j) = (∑ j : Fin s, (f i + f j)) - (f i + f i) := fun i => by
    refine eq_sub_of_add_eq ?_
    calc (∑ j : Fin s, G i j) + (f i + f i)
        = (∑ j : Fin s, G i j) + ∑ j : Fin s, (if i = j then f i + f j else 0) := by simp
      _ = ∑ j : Fin s, (G i j + (if i = j then f i + f j else 0)) :=
            (Finset.sum_add_distrib).symm
      _ = ∑ j : Fin s, (f i + f j) :=
            Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [G, h]
  simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]; ring

theorem paley_offdiag_binom_sum {s : ℕ} (A : Fin s → Fin s → ℤ) (x : Fin s → ℤ)
    (hsym : ∀ i j, A i j = A j i)
    (hdiag : ∀ i, A i i = 0)
    (hpm : ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1) :
    2 * offDiagSum A x =
      ((s : ℤ) - 1) * (∑ i : Fin s, (x i) ^ 2) +
      (∑ i : Fin s, ∑ j : Fin s, A i j * x i * x j) -
      (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), (x i + A i j * x j)) := by
  have hterm : ∀ i : Fin s, ∀ j ∈ Finset.univ.filter (fun j => i < j),
      2 * binom2 (x i + A i j * x j) =
        ((x i) ^ 2 + (x j) ^ 2) + 2 * (A i j * x i * x j) - (x i + A i j * x j) := by
    intro i j hj
    have hsq : A i j ^ 2 = 1 := by
      rcases hpm i j (ne_of_lt (Finset.mem_filter.mp hj).2) with h | h <;> rw [h] <;> norm_num
    rw [two_mul_binom2]; linear_combination (x j) ^ 2 * hsq
  have h2off :
      2 * offDiagSum A x =
        (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), ((x i) ^ 2 + (x j) ^ 2)) +
        2 * (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), (A i j * x i * x j)) -
        (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), (x i + A i j * x j)) := by
    unfold offDiagSum; rw [Finset.mul_sum]
    have hinner : ∀ i : Fin s,
        2 * (∑ j ∈ Finset.univ.filter (fun j => i < j), binom2 (x i + A i j * x j)) =
          (∑ j ∈ Finset.univ.filter (fun j => i < j), ((x i) ^ 2 + (x j) ^ 2)) +
          2 * (∑ j ∈ Finset.univ.filter (fun j => i < j), (A i j * x i * x j)) -
          (∑ j ∈ Finset.univ.filter (fun j => i < j), (x i + A i j * x j)) := fun i => by
      rw [Finset.mul_sum, Finset.sum_congr rfl (hterm i), Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsqsum :
      (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), ((x i) ^ 2 + (x j) ^ 2)) =
        ((s : ℤ) - 1) * (∑ i : Fin s, (x i) ^ 2) := by
    have h := two_mul_sum_lt_add (fun i : Fin s => (x i) ^ 2); omega
  have hcross :
      2 * (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), (A i j * x i * x j)) =
        ∑ i : Fin s, ∑ j : Fin s, A i j * x i * x j := by
    refine two_mul_sum_lt_eq_sum_all (fun i j => A i j * x i * x j) ?_ ?_
    · intro i j; dsimp only; rw [hsym i j]; ring
    · intro i; dsimp only; rw [hdiag i]; ring
  rw [h2off, hsqsum, hcross]

/-! ### 3. Spectral Upper Bounds -/

private lemma sq_sum_le_fin_mul_sum_sq {s : ℕ} (f : Fin s → ℝ) :
    (∑ i : Fin s, f i) ^ 2 ≤ (s : ℝ) * ∑ i : Fin s, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin s, ∑ j : Fin s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i : Fin s, ∑ j : Fin s, (f i - f j) ^ 2 =
      2 * (s : ℝ) * (∑ i : Fin s, (f i) ^ 2) - 2 * (∑ i : Fin s, f i) ^ 2 := by
    have hpt : ∀ i j : Fin s, (f i - f j) ^ 2 = (f i) ^ 2 + (f j) ^ 2 - 2 * (f i * f j) :=
      fun _ _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]; ring
  linarith

theorem paley_quadratic_spectral_bound {s : ℕ} (A : Fin s → Fin s → ℤ) (x : Fin s → ℤ)
    (lam : ℝ)
    (hspec : ∑ i : Fin s, ∑ j : Fin s, (A i j : ℝ) * (x i : ℝ) * (x j : ℝ) ≤
      lam * ∑ i : Fin s, (x i : ℝ) ^ 2) :
    ((s : ℝ) - 1) * (∑ i : Fin s, (x i : ℝ) ^ 2) +
      (∑ i : Fin s, ∑ j : Fin s, (A i j : ℝ) * (x i : ℝ) * (x j : ℝ)) ≤
      ((s : ℝ) - 1 + lam) * (∑ i : Fin s, (x i : ℝ) ^ 2) := by
  linarith

theorem paley_spectral_bound {s : ℕ} (A : Fin s → Fin s → ℤ) (x : Fin s → ℤ)
    (lam H : ℝ)
    (hsym : ∀ i j, A i j = A j i)
    (hdiag : ∀ i, A i i = 0)
    (hpm : ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1)
    (hspec : ∑ i : Fin s, ∑ j : Fin s, (A i j : ℝ) * (x i : ℝ) * (x j : ℝ) ≤
      lam * ∑ i : Fin s, (x i : ℝ) ^ 2)
    (hQ : ∑ i : Fin s, (x i : ℝ) ^ 2 ≤ H)
    (hcoeff : 0 ≤ (s : ℝ) - 1 + lam) :
    2 * (offDiagSum A x : ℝ) ≤
      ((s : ℝ) - 1 + lam) * H + (s : ℝ) * Real.sqrt ((s : ℝ) * H) := by
  have hidR :
      2 * (offDiagSum A x : ℝ) =
        ((s : ℝ) - 1) * (∑ i : Fin s, (x i : ℝ) ^ 2) +
        (∑ i : Fin s, ∑ j : Fin s, (A i j : ℝ) * (x i : ℝ) * (x j : ℝ)) -
        (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          ((x i : ℝ) + (A i j : ℝ) * (x j : ℝ))) := by
    exact_mod_cast paley_offdiag_binom_sum A x hsym hdiag hpm
  have hquad :
      ((s : ℝ) - 1) * (∑ i : Fin s, (x i : ℝ) ^ 2) +
        (∑ i : Fin s, ∑ j : Fin s, (A i j : ℝ) * (x i : ℝ) * (x j : ℝ)) ≤
        ((s : ℝ) - 1 + lam) * H :=
    (paley_quadratic_spectral_bound A x lam hspec).trans (mul_le_mul_of_nonneg_left hQ hcoeff)
  have hlin_pt :
      -(∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          ((x i : ℝ) + (A i j : ℝ) * (x j : ℝ))) ≤
        ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), (|(x i : ℝ)| + |(x j : ℝ)|) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hAabs : |(A i j : ℝ)| = 1 := by
      rcases hpm i j (ne_of_lt (Finset.mem_filter.mp hj).2) with h | h <;> simp [h]
    have h1 := neg_le_abs ((x i : ℝ) + (A i j : ℝ) * (x j : ℝ))
    have h2 := abs_add_le (x i : ℝ) ((A i j : ℝ) * (x j : ℝ))
    rw [abs_mul, hAabs, one_mul] at h2; linarith
  have hlin_sum :
      (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), (|(x i : ℝ)| + |(x j : ℝ)|)) =
        ((s : ℝ) - 1) * (∑ i : Fin s, |(x i : ℝ)|) := by
    have h := two_mul_sum_lt_add (fun i : Fin s => |(x i : ℝ)|); linarith
  have habs_nn : 0 ≤ ∑ i : Fin s, |(x i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hcs_sq : (∑ i : Fin s, |(x i : ℝ)|) ^ 2 ≤ (s : ℝ) * H := by
    have hcs := sq_sum_le_fin_mul_sum_sq (fun i : Fin s => |(x i : ℝ)|)
    simp only [sq_abs] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg s))
  have hlin_bound :
      ((s : ℝ) - 1) * (∑ i : Fin s, |(x i : ℝ)|) ≤ (s : ℝ) * Real.sqrt ((s : ℝ) * H) :=
    (by nlinarith : ((s : ℝ) - 1) * (∑ i : Fin s, |(x i : ℝ)|) ≤
      (s : ℝ) * (∑ i : Fin s, |(x i : ℝ)|)).trans
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hcs_sq) (Nat.cast_nonneg s))
  linarith

/-! ### 4. Eisenstein A₂ 48²× CRT Quadratic Bonus -/

theorem eisenstein_crt_quadratic_bonus :
    ((4 / 3 : ℝ) / (1 / 36 : ℝ)) ^ 2 = 2304 ∧ (2 : ℝ) ^ (11 : ℕ) < 2304 := by
  norm_num

end LHalf2CompactV3.PaleyBinomialCRT
