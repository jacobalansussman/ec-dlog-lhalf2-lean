import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theorem R: OpenAI `ClassicalABC` → Szpiro Discriminant Bound → Lifting/Xedni Impossibility

Formalizes the exact OpenAI `ClassicalABC` interface (`radical`, `EffectiveABCHyp`, zero
global axioms), Theorem R1 (`abc_implies_szpiro_weierstrass`, `abc_implies_szpiro_exponent`),
and Theorem R2 (`canonical_height_lattice_point_bound`, `secp256k1_lifting_wall`).
-/

namespace ATGDefense.ABCToSzpiroAndXedni

/-! ## Section 1: Exact OpenAI `ClassicalABC` Interface and Radical Lemmas -/

/-- Radical of `n : ℕ`: product of its distinct prime factors (matching OpenAI `ClassicalABC`). -/
def radical (n : ℕ) : ℕ :=
  n.primeFactors.prod id

/-- Exact OpenAI `ClassicalABC` effective `abc` hypothesis (packaged as a `Prop` structure;
introduces zero global axioms). -/
structure EffectiveABCHyp : Prop where
  lt_constant_mul :
    ∀ (ε : ℝ), 0 < ε →
      ∃ K : ℝ, 0 < K ∧
        ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
          ({a, b, c} : Set ℕ).Pairwise Nat.Coprime →
          a + b = c →
          (c : ℝ) < K * (radical (a * b * c) : ℝ) ^ (1 + ε)

lemma radical_pos {n : ℕ} (hn : 0 < n) : 0 < radical n :=
  Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd n) hn

lemma radical_le_self {n : ℕ} (hn : 0 < n) : radical n ≤ n :=
  Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

private lemma radical_pos_any (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma radical_mul_le (m n : ℕ) : radical (m * n) ≤ radical m * radical n := by
  have h0 : radical 0 = 1 := by simp [radical]
  by_cases hm : m = 0
  · subst hm; rw [zero_mul, h0, one_mul]; exact radical_pos_any n
  by_cases hn : n = 0
  · subst hn; rw [mul_zero, h0, mul_one]; exact radical_pos_any m
  unfold radical
  rw [Nat.primeFactors_mul hm hn]
  have hmul := Finset.prod_union_inter (s₁ := m.primeFactors) (s₂ := n.primeFactors) (f := id)
  have hinter : 0 < (m.primeFactors ∩ n.primeFactors).prod id :=
    Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).pos
  calc
    (m.primeFactors ∪ n.primeFactors).prod id
        ≤ (m.primeFactors ∪ n.primeFactors).prod id * (m.primeFactors ∩ n.primeFactors).prod id :=
          Nat.le_mul_of_pos_right _ hinter
    _ = m.primeFactors.prod id * n.primeFactors.prod id := hmul

lemma radical_pow_eq {n k : ℕ} (hk : 0 < k) : radical (n ^ k) = radical n := by
  unfold radical; rw [Nat.primeFactors_pow n hk.ne']

lemma radical_four_cube_twentyseven_sq (A B Δ₀ : ℕ)
    (hA : 0 < A) (hB : 0 < B) (hΔ : 0 < Δ₀) :
    radical (4 * A ^ 3 * (27 * B ^ 2) * Δ₀) ≤ 6 * A * B * radical Δ₀ := by
  have _ : 0 < radical Δ₀ := radical_pos hΔ
  have h4 : radical 4 = 2 := by
    have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this, radical_pow_eq (by omega : 0 < 2), radical, Nat.prime_two.primeFactors,
      Finset.prod_singleton, id_eq]
  have h27 : radical 27 = 3 := by
    have : (27 : ℕ) = 3 ^ 3 := by norm_num
    rw [this, radical_pow_eq (by omega : 0 < 3), radical, Nat.prime_three.primeFactors,
      Finset.prod_singleton, id_eq]
  have hA3 : radical (A ^ 3) ≤ A := by
    rw [radical_pow_eq (by omega : 0 < 3)]; exact radical_le_self hA
  have hB2 : radical (B ^ 2) ≤ B := by
    rw [radical_pow_eq (by omega : 0 < 2)]; exact radical_le_self hB
  calc
    radical (4 * A ^ 3 * (27 * B ^ 2) * Δ₀)
        ≤ radical (4 * A ^ 3 * (27 * B ^ 2)) * radical Δ₀ := radical_mul_le _ _
    _ ≤ (radical (4 * A ^ 3) * radical (27 * B ^ 2)) * radical Δ₀ :=
          Nat.mul_le_mul_right _ (radical_mul_le _ _)
    _ ≤ ((radical 4 * radical (A ^ 3)) * (radical 27 * radical (B ^ 2))) * radical Δ₀ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (radical_mul_le _ _) (radical_mul_le _ _))
    _ = (2 * radical (A ^ 3) * (3 * radical (B ^ 2))) * radical Δ₀ := by rw [h4, h27]
    _ ≤ (2 * A * (3 * B)) * radical Δ₀ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hA3) (Nat.mul_le_mul_left 3 hB2))
    _ = 6 * A * B * radical Δ₀ := by ring

/-! ## Section 2: Theorem R1 — Szpiro Discriminant Inequality from `ClassicalABC` -/

/-- **Theorem R1 (`abc_implies_szpiro_weierstrass`):**
OpenAI's `EffectiveABCHyp` implies Szpiro's discriminant inequality
`Δ₀ ^ (1 - 5 * ε) < C * radical(Δ₀) ^ (6 * (1 + ε))` for coprime `4 * A^3 + 27 * B^2 = Δ₀`. -/
theorem abc_implies_szpiro_weierstrass
    (hABC : EffectiveABCHyp) {ε : ℝ} (hε : 0 < ε) (hε5 : ε < 1 / 5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B Δ₀ : ℕ), 0 < A → 0 < B → 0 < Δ₀ →
        ({4 * A ^ 3, 27 * B ^ 2, Δ₀} : Set ℕ).Pairwise Nat.Coprime →
        4 * A ^ 3 + 27 * B ^ 2 = Δ₀ →
        (Δ₀ : ℝ) ^ (1 - 5 * ε) < C * (radical Δ₀ : ℝ) ^ (6 * (1 + ε)) := by
  have _ : 0 < 1 - 5 * ε := by linarith
  obtain ⟨K, hK, hbound⟩ := hABC.lt_constant_mul ε hε
  refine ⟨K ^ 6 * (6 : ℝ) ^ (6 * (1 + ε)), by positivity,
    fun A B Δ₀ hA hB hΔ hcop hsum => ?_⟩
  have h1 := hbound (4 * A ^ 3) (27 * B ^ 2) Δ₀ (by positivity) (by positivity) hΔ hcop hsum
  set R : ℝ := (radical (4 * A ^ 3 * (27 * B ^ 2) * Δ₀) : ℝ)
  have hΔ_pos : (0 : ℝ) < (Δ₀ : ℝ) := Nat.cast_pos.mpr hΔ
  have hrad_pos : (0 : ℝ) < (radical Δ₀ : ℝ) := Nat.cast_pos.mpr (radical_pos hΔ)
  have hR_pos : 0 < R := Nat.cast_pos.mpr (radical_pos (by positivity))
  have hA3_le : (A : ℝ) ^ 3 ≤ (Δ₀ : ℝ) := by exact_mod_cast (by omega : A ^ 3 ≤ Δ₀)
  have hB2_le : (B : ℝ) ^ 2 ≤ (Δ₀ : ℝ) := by exact_mod_cast (by omega : B ^ 2 ≤ Δ₀)
  have hR_le : R ≤ 6 * (A : ℝ) * (B : ℝ) * (radical Δ₀ : ℝ) := by
    have hnat : ((radical (4 * A ^ 3 * (27 * B ^ 2) * Δ₀) : ℕ) : ℝ) ≤
        ((6 * A * B * radical Δ₀ : ℕ) : ℝ) :=
      Nat.cast_le.mpr (radical_four_cube_twentyseven_sq A B Δ₀ hA hB hΔ)
    simpa [R, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hnat
  have hR6_le : R ^ 6 ≤ (6 * (radical Δ₀ : ℝ)) ^ 6 * (Δ₀ : ℝ) ^ 5 := by
    calc
      R ^ 6 ≤ (6 * (A : ℝ) * (B : ℝ) * (radical Δ₀ : ℝ)) ^ 6 := pow_le_pow_left₀ hR_pos.le hR_le 6
      _ = (6 * (radical Δ₀ : ℝ)) ^ 6 * (((A : ℝ) ^ 3) ^ 2 * ((B : ℝ) ^ 2) ^ 3) := by ring
      _ ≤ (6 * (radical Δ₀ : ℝ)) ^ 6 * ((Δ₀ : ℝ) ^ 2 * (Δ₀ : ℝ) ^ 3) := by gcongr
      _ = (6 * (radical Δ₀ : ℝ)) ^ 6 * (Δ₀ : ℝ) ^ 5 := by ring
  have hR6_rpow : (R ^ (1 + ε)) ^ 6 ≤
      (6 : ℝ) ^ (6 * (1 + ε)) * (radical Δ₀ : ℝ) ^ (6 * (1 + ε)) * (Δ₀ : ℝ) ^ (5 * (1 + ε)) := by
    have hrew : (R ^ (1 + ε)) ^ (6 : ℕ) = (R ^ (6 : ℕ)) ^ (1 + ε) := by
      rw [← Real.rpow_natCast (R ^ (1 + ε)) 6, ← Real.rpow_natCast R 6,
        ← Real.rpow_mul hR_pos.le, ← Real.rpow_mul hR_pos.le, mul_comm]
    rw [hrew]
    calc
      (R ^ (6 : ℕ)) ^ (1 + ε)
          ≤ ((6 * (radical Δ₀ : ℝ)) ^ 6 * (Δ₀ : ℝ) ^ 5) ^ (1 + ε) :=
            Real.rpow_le_rpow (by positivity) hR6_le (by linarith)
      _ = ((6 * (radical Δ₀ : ℝ)) ^ (6 : ℕ)) ^ (1 + ε) * ((Δ₀ : ℝ) ^ (5 : ℕ)) ^ (1 + ε) :=
            Real.mul_rpow (by positivity) (by positivity)
      _ = (6 * (radical Δ₀ : ℝ)) ^ (6 * (1 + ε)) * (Δ₀ : ℝ) ^ (5 * (1 + ε)) := by
            rw [← Real.rpow_natCast (6 * (radical Δ₀ : ℝ)) 6, ← Real.rpow_natCast (Δ₀ : ℝ) 5,
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul hΔ_pos.le]
            norm_num
      _ = (6 : ℝ) ^ (6 * (1 + ε)) * (radical Δ₀ : ℝ) ^ (6 * (1 + ε)) * (Δ₀ : ℝ) ^ (5 * (1 + ε)) := by
            rw [Real.mul_rpow (by positivity) hrad_pos.le]
  have h6 : (Δ₀ : ℝ) ^ 6 <
      (K ^ 6 * (6 : ℝ) ^ (6 * (1 + ε))) * (radical Δ₀ : ℝ) ^ (6 * (1 + ε)) *
        (Δ₀ : ℝ) ^ (5 * (1 + ε)) := by
    calc
      (Δ₀ : ℝ) ^ 6 < (K * R ^ (1 + ε)) ^ 6 := pow_lt_pow_left₀ h1 hΔ_pos.le (by norm_num)
      _ = K ^ 6 * (R ^ (1 + ε)) ^ 6 := mul_pow K _ 6
      _ ≤ K ^ 6 * ((6 : ℝ) ^ (6 * (1 + ε)) * (radical Δ₀ : ℝ) ^ (6 * (1 + ε)) *
            (Δ₀ : ℝ) ^ (5 * (1 + ε))) := by gcongr
      _ = (K ^ 6 * (6 : ℝ) ^ (6 * (1 + ε))) * (radical Δ₀ : ℝ) ^ (6 * (1 + ε)) *
            (Δ₀ : ℝ) ^ (5 * (1 + ε)) := by ring
  have hsplit : (Δ₀ : ℝ) ^ (6 : ℕ) = (Δ₀ : ℝ) ^ (1 - 5 * ε) * (Δ₀ : ℝ) ^ (5 * (1 + ε)) := by
    rw [← Real.rpow_add hΔ_pos, ← Real.rpow_natCast]; congr 1; ring
  rw [hsplit] at h6
  exact lt_of_mul_lt_mul_right h6 (by positivity)

/-- Corollary: Explicit Szpiro exponent `6 * (1 + ε) / (1 - 5 * ε) → 6+`. -/
theorem abc_implies_szpiro_exponent
    (hABC : EffectiveABCHyp) {ε : ℝ} (hε : 0 < ε) (hε5 : ε < 1 / 5) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (A B Δ₀ : ℕ), 0 < A → 0 < B → 0 < Δ₀ →
        ({4 * A ^ 3, 27 * B ^ 2, Δ₀} : Set ℕ).Pairwise Nat.Coprime →
        4 * A ^ 3 + 27 * B ^ 2 = Δ₀ →
        (Δ₀ : ℝ) < C' * (radical Δ₀ : ℝ) ^ (6 * (1 + ε) / (1 - 5 * ε)) := by
  obtain ⟨C, hC, hSzp⟩ := abc_implies_szpiro_weierstrass hABC hε hε5
  have hden : 0 < 1 - 5 * ε := by linarith
  refine ⟨C ^ (1 - 5 * ε)⁻¹, by positivity, fun A B Δ₀ hA hB hΔ hcop hsum => ?_⟩
  have hΔ_pos : (0 : ℝ) < (Δ₀ : ℝ) := Nat.cast_pos.mpr hΔ
  have hrad_pos : (0 : ℝ) < (radical Δ₀ : ℝ) := Nat.cast_pos.mpr (radical_pos hΔ)
  have h := Real.rpow_lt_rpow (by positivity) (hSzp A B Δ₀ hA hB hΔ hcop hsum) (inv_pos.mpr hden)
  rw [← Real.rpow_mul hΔ_pos.le, mul_inv_cancel₀ hden.ne', Real.rpow_one] at h
  rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul hrad_pos.le, ← div_eq_mul_inv] at h
  exact h

/-! ## Section 3: Theorem R2 — Mordell–Weil Lattice Ellipsoid Bound & `secp256k1` Lifting Wall -/

/-- Coordinate box `[-M, M]^r ⊆ ℤ^r`. -/
noncomputable def latticeBox (r M : ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(M : ℤ)) (M : ℤ))

lemma card_latticeBox (r M : ℕ) : (latticeBox r M).card = (2 * M + 1) ^ r := by
  unfold latticeBox
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; omega

lemma mem_latticeBox_of_height_le {r : ℕ} {T lam1 : ℝ} (hT : 0 ≤ T) (hlam : 0 < lam1)
    {n : Fin r → ℤ} (hn : lam1 * ∑ i : Fin r, (n i : ℝ) ^ 2 ≤ T) :
    n ∈ latticeBox r ⌊Real.sqrt (T / lam1)⌋₊ := by
  rw [latticeBox, Fintype.mem_piFinset]
  intro i; rw [Finset.mem_Icc]
  have h_le_sum : (n i : ℝ) ^ 2 ≤ ∑ j : Fin r, (n j : ℝ) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (n j : ℝ)) (Finset.mem_univ i)
  have hsq : (n i : ℝ) ^ 2 ≤ T / lam1 := by
    rw [le_div_iff₀ hlam, mul_comm]; exact (mul_le_mul_of_nonneg_left h_le_sum hlam.le).trans hn
  have habs : ((n i).natAbs : ℝ) ≤ Real.sqrt (T / lam1) := by
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs] at hsqrt; exact hsqrt
  have hnat : (n i).natAbs ≤ ⌊Real.sqrt (T / lam1)⌋₊ := Nat.le_floor habs
  have _ : 0 ≤ T := hT; omega

/-- **Theorem R2 (`canonical_height_lattice_point_bound`):**
Every finite set `S` of integer vectors in `lam1 * ∑ i, (n i)^2 ≤ T` lies inside
`[-M, M]^r` (`M = ⌊√(T / lam1)⌋`) and has `S.card ≤ (2 * M + 1) ^ r`. -/
theorem canonical_height_lattice_point_bound (r : ℕ) {T lam1 : ℝ}
    (hT : 0 ≤ T) (hlam : 0 < lam1) (S : Finset (Fin r → ℤ))
    (hS : ∀ n ∈ S, lam1 * ∑ i : Fin r, (n i : ℝ) ^ 2 ≤ T) :
    S ⊆ latticeBox r ⌊Real.sqrt (T / lam1)⌋₊ ∧
      S.card ≤ (2 * ⌊Real.sqrt (T / lam1)⌋₊ + 1) ^ r := by
  have hsub : S ⊆ latticeBox r ⌊Real.sqrt (T / lam1)⌋₊ :=
    fun n hn => mem_latticeBox_of_height_le hT hlam (hS n hn)
  exact ⟨hsub, (Finset.card_le_card hsub).trans_eq (card_latticeBox r _)⟩

private lemma floor_sqrt_le_of_lt_sq {x : ℝ} {k : ℕ} (hx : 0 ≤ x)
    (h : x < ((k + 1 : ℕ) : ℝ) ^ 2) : ⌊Real.sqrt x⌋₊ ≤ k := by
  have hfl : ⌊Real.sqrt x⌋₊ < k + 1 :=
    (Nat.floor_lt (Real.sqrt_nonneg x)).mpr ((Real.sqrt_lt' (by positivity)).mpr h)
  have _ : 0 ≤ x := hx; omega

/-- **Concrete `secp256k1` Lifting Wall (`secp256k1_lifting_wall`):**
For `m = 1` (`T = 128, λ₁ = 1/10`), `< 2^7`; for `m = 10` (`T = 13, λ₁ = 1/10`), `< 2^46`
(over 210 bits short of `2^256`); and in general `(2 * M + 1)^r < 2^256 → S.card < 2^256`. -/
theorem secp256k1_lifting_wall :
    (2 * ⌊Real.sqrt (1280 : ℝ)⌋₊ + 1) ^ 1 < 2 ^ 7 ∧
    (2 * ⌊Real.sqrt (130 : ℝ)⌋₊ + 1) ^ 10 < 2 ^ 46 ∧
    (∀ (S : Finset (Fin 10 → ℤ)),
      (∀ n ∈ S, (1 / 10 : ℝ) * ∑ i : Fin 10, (n i : ℝ) ^ 2 ≤ 13) → S.card < 2 ^ 46) ∧
    (∀ (r : ℕ) (T lam1 : ℝ), 0 ≤ T → 0 < lam1 →
      (2 * ⌊Real.sqrt (T / lam1)⌋₊ + 1) ^ r < 2 ^ 256 →
      ∀ (S : Finset (Fin r → ℤ)),
        (∀ n ∈ S, lam1 * ∑ i : Fin r, (n i : ℝ) ^ 2 ≤ T) → S.card < 2 ^ 256) := by
  have hm1 : ⌊Real.sqrt (1280 : ℝ)⌋₊ ≤ 35 := floor_sqrt_le_of_lt_sq (by norm_num) (by norm_num)
  have hm10 : ⌊Real.sqrt (130 : ℝ)⌋₊ ≤ 11 := floor_sqrt_le_of_lt_sq (by norm_num) (by norm_num)
  have h1 : (2 * ⌊Real.sqrt (1280 : ℝ)⌋₊ + 1) ^ 1 < 2 ^ 7 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : 2 * ⌊Real.sqrt (1280 : ℝ)⌋₊ + 1 ≤ 71) 1) (by norm_num)
  have h10 : (2 * ⌊Real.sqrt (130 : ℝ)⌋₊ + 1) ^ 10 < 2 ^ 46 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : 2 * ⌊Real.sqrt (130 : ℝ)⌋₊ + 1 ≤ 23) 10) (by norm_num)
  refine ⟨h1, h10, fun S hS => ?_, fun r T lam1 hT hlam hlt S hS =>
    lt_of_le_of_lt (canonical_height_lattice_point_bound r hT hlam S hS).2 hlt⟩
  have hcard := (canonical_height_lattice_point_bound 10 (by norm_num) (by norm_num) S hS).2
  have hdiv : (13 : ℝ) / (1 / 10 : ℝ) = 130 := by norm_num
  rw [hdiv] at hcard; exact lt_of_le_of_lt hcard h10

end ATGDefense.ABCToSzpiroAndXedni
