import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

/-!
# Four-Factor Elliptic Net Root-Free Cancellation (Sections 16, 18.3 & 23.2)
Formalizes Eq. (23.1), Bézout root-free recovery, and Lemma 23.1 / Eq. (23.4) of
Kiltz's L[1/2, 2] paper.
-/

namespace LHalf2.FourFactorNet

open scoped BigOperators

section IsotropicLifts

/-- Integral basis vectors from Section 16 (lines 1914–1916). -/
def e1Vec (a₀ b₀ : ℤ) : Fin 4 → ℤ := ![1, 0, a₀, b₀]
def e2Vec (a₀ b₀ : ℤ) : Fin 4 → ℤ := ![0, 1, -b₀, a₀]
def d1Vec (a₀ b₀ inv2 : ℤ) : Fin 4 → ℤ := ![inv2, 0, -a₀ * inv2, -b₀ * inv2]
def d2Vec (a₀ b₀ inv2 : ℤ) : Fin 4 → ℤ := ![0, inv2, b₀ * inv2, -a₀ * inv2]

/-- Vectors `a = j • e₁ + k • e₂`, `b = j • d₂ - k • d₁`, `u(x) = e₁ + x • d₂`, `v(x) = e₂ - x • d₁`. -/
def aVec (a₀ b₀ j k : ℤ) : Fin 4 → ℤ := j • e1Vec a₀ b₀ + k • e2Vec a₀ b₀
def bVec (a₀ b₀ inv2 j k : ℤ) : Fin 4 → ℤ := j • d2Vec a₀ b₀ inv2 - k • d1Vec a₀ b₀ inv2
def uVec (a₀ b₀ inv2 x : ℤ) : Fin 4 → ℤ := e1Vec a₀ b₀ + x • d2Vec a₀ b₀ inv2
def vVec (a₀ b₀ inv2 x : ℤ) : Fin 4 → ℤ := e2Vec a₀ b₀ - x • d1Vec a₀ b₀ inv2

/-- Exact identity `a + x • b = j • u(x) + k • v(x)` (hence congruent mod `ℓ`). -/
theorem aVec_add_smul_bVec (a₀ b₀ inv2 j k x : ℤ) :
    aVec a₀ b₀ j k + x • bVec a₀ b₀ inv2 j k =
      j • uVec a₀ b₀ inv2 x + k • vVec a₀ b₀ inv2 x := by
  ext i; fin_cases i <;> simp [aVec, bVec, uVec, vVec, e1Vec, e2Vec, d1Vec, d2Vec] <;> ring

private lemma dotProduct_fin4 (u v : Fin 4 → ℤ) :
    dotProduct u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp [dotProduct, Fin.sum_univ_four]

theorem dotProduct_aVec_aVec_eq (a₀ b₀ j k : ℤ) :
    dotProduct (aVec a₀ b₀ j k) (aVec a₀ b₀ j k) = (j ^ 2 + k ^ 2) * (a₀ ^ 2 + b₀ ^ 2 + 1) := by
  rw [dotProduct_fin4]; simp [aVec, e1Vec, e2Vec]; ring

theorem dotProduct_bVec_bVec_eq (a₀ b₀ inv2 j k : ℤ) :
    dotProduct (bVec a₀ b₀ inv2 j k) (bVec a₀ b₀ inv2 j k) =
      (j ^ 2 + k ^ 2) * inv2 ^ 2 * (a₀ ^ 2 + b₀ ^ 2 + 1) := by
  rw [dotProduct_fin4]; simp [bVec, d1Vec, d2Vec]; ring

theorem dotProduct_aVec_bVec_eq (a₀ b₀ inv2 j k : ℤ) :
    dotProduct (aVec a₀ b₀ j k) (bVec a₀ b₀ inv2 j k) = 0 := by
  rw [dotProduct_fin4]; simp [aVec, bVec, e1Vec, e2Vec, d1Vec, d2Vec]; ring

private lemma dvd_sq_add_sq_add_one {ℓ : ℤ} {a₀ b₀ : ℤ}
    (hab : a₀ ^ 2 + b₀ ^ 2 ≡ -1 [ZMOD ℓ]) : ℓ ∣ a₀ ^ 2 + b₀ ^ 2 + 1 := by
  have h := hab.symm.dvd
  have heq : a₀ ^ 2 + b₀ ^ 2 + 1 = a₀ ^ 2 + b₀ ^ 2 - (-1) := by ring
  rw [heq]; exact h

/-- Eq. (23.1) for the explicit integral lifts: `ℓ ∣ a ⬝ᵥ a`, `ℓ ∣ b ⬝ᵥ b`, `ℓ ∣ a ⬝ᵥ b`. -/
theorem eq23_1_explicit {ℓ : ℕ} {a₀ b₀ inv2 j k : ℤ}
    (hab : a₀ ^ 2 + b₀ ^ 2 ≡ -1 [ZMOD (ℓ : ℤ)]) :
    ((ℓ : ℤ) ∣ dotProduct (aVec a₀ b₀ j k) (aVec a₀ b₀ j k)) ∧
    ((ℓ : ℤ) ∣ dotProduct (bVec a₀ b₀ inv2 j k) (bVec a₀ b₀ inv2 j k)) ∧
    ((ℓ : ℤ) ∣ dotProduct (aVec a₀ b₀ j k) (bVec a₀ b₀ inv2 j k)) := by
  have h0 : (ℓ : ℤ) ∣ a₀ ^ 2 + b₀ ^ 2 + 1 := dvd_sq_add_sq_add_one hab
  refine ⟨?_, ?_, ?_⟩
  · rw [dotProduct_aVec_aVec_eq]; exact dvd_mul_of_dvd_right h0 _
  · rw [dotProduct_bVec_bVec_eq]; exact dvd_mul_of_dvd_right h0 _
  · rw [dotProduct_aVec_bVec_eq]; exact dvd_zero _

private lemma dotProduct_modEq {ℓ : ℤ} {u₁ u₂ v₁ v₂ : Fin 4 → ℤ}
    (hu : ∀ i, u₁ i ≡ u₂ i [ZMOD ℓ]) (hv : ∀ i, v₁ i ≡ v₂ i [ZMOD ℓ]) :
    dotProduct u₁ v₁ ≡ dotProduct u₂ v₂ [ZMOD ℓ] := by
  rw [dotProduct_fin4, dotProduct_fin4]
  exact (((hu 0).mul (hv 0)).add ((hu 1).mul (hv 1))).add ((hu 2).mul (hv 2)) |>.add ((hu 3).mul (hv 3))

/-- Eq. (23.1) for ANY integral lifts `e1', e2', d1', d2'` congruent to `e1, e2, d1, d2` mod `ℓ`. -/
theorem eq23_1_general_lifts {ℓ : ℕ} {a₀ b₀ inv2 j k x : ℤ}
    (hab : a₀ ^ 2 + b₀ ^ 2 ≡ -1 [ZMOD (ℓ : ℤ)])
    (e1' e2' d1' d2' : Fin 4 → ℤ)
    (he1 : ∀ i, e1' i ≡ e1Vec a₀ b₀ i [ZMOD (ℓ : ℤ)])
    (he2 : ∀ i, e2' i ≡ e2Vec a₀ b₀ i [ZMOD (ℓ : ℤ)])
    (hd1 : ∀ i, d1' i ≡ d1Vec a₀ b₀ inv2 i [ZMOD (ℓ : ℤ)])
    (hd2 : ∀ i, d2' i ≡ d2Vec a₀ b₀ inv2 i [ZMOD (ℓ : ℤ)]) :
    let a := j • e1' + k • e2'
    let b := j • d2' - k • d1'
    let u := e1' + x • d2'
    let v := e2' - x • d1'
    ((ℓ : ℤ) ∣ dotProduct a a) ∧
    ((ℓ : ℤ) ∣ dotProduct b b) ∧
    ((ℓ : ℤ) ∣ dotProduct a b) ∧
    (∀ i, (a + x • b) i ≡ (j • u + k • v) i [ZMOD (ℓ : ℤ)]) := by
  intro a b u v
  have ha : ∀ i, a i ≡ aVec a₀ b₀ j k i [ZMOD (ℓ : ℤ)] := fun i =>
    ((Int.ModEq.refl j).mul (he1 i)).add ((Int.ModEq.refl k).mul (he2 i))
  have hb : ∀ i, b i ≡ bVec a₀ b₀ inv2 j k i [ZMOD (ℓ : ℤ)] := fun i =>
    ((Int.ModEq.refl j).mul (hd2 i)).sub ((Int.ModEq.refl k).mul (hd1 i))
  rcases eq23_1_explicit (ℓ := ℓ) (inv2 := inv2) (j := j) (k := k) hab with ⟨haa, hbb, hab'⟩
  have hmod_aa : dotProduct a a ≡ 0 [ZMOD (ℓ : ℤ)] :=
    (dotProduct_modEq ha ha).trans (Int.modEq_zero_iff_dvd.mpr haa)
  have hmod_bb : dotProduct b b ≡ 0 [ZMOD (ℓ : ℤ)] :=
    (dotProduct_modEq hb hb).trans (Int.modEq_zero_iff_dvd.mpr hbb)
  have hmod_ab : dotProduct a b ≡ 0 [ZMOD (ℓ : ℤ)] :=
    (dotProduct_modEq ha hb).trans (Int.modEq_zero_iff_dvd.mpr hab')
  refine ⟨Int.modEq_zero_iff_dvd.mp hmod_aa, Int.modEq_zero_iff_dvd.mp hmod_bb,
    Int.modEq_zero_iff_dvd.mp hmod_ab, fun i => ?_⟩
  have heq : (a + x • b) i = (j • u + k • v) i := by
    simp only [a, b, u, v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [heq]

end IsotropicLifts

section BezoutRecovery

/-- For any odd `ℓ` (in particular any odd prime `ℓ > 3`), `ℓ + 2` and `ℓ + 4` are coprime. -/
theorem coprime_add_two_add_four {ℓ : ℕ} (hodd : Odd ℓ) : Nat.Coprime (ℓ + 2) (ℓ + 4) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have h1 : Nat.gcd (ℓ + 2) (ℓ + 4) = Nat.gcd (ℓ + 2) 2 := by
    have hsplit : ℓ + 4 = 2 + (ℓ + 2) := by omega
    rw [hsplit, Nat.gcd_add_self_right]
  rw [h1]
  rcases hodd with ⟨k, rfl⟩
  have h2 : 2 * k + 1 + 2 = 1 + 2 * (k + 1) := by omega
  rw [h2, Nat.gcd_add_mul_left_left, Nat.gcd_one_left]

/-- General Bézout root-free recovery in `Rˣ` (any `CommRing R`):
    from `x ^ m = r₁` and `x ^ n = r₂` with `Nat.Coprime m n`, recover `x` without roots. -/
theorem bezout_recover_unit {R : Type*} [CommRing R] {m n : ℕ} (hcop : Nat.Coprime m n)
    (x r₁ r₂ : Rˣ) (h₁ : x ^ m = r₁) (h₂ : x ^ n = r₂) :
    r₁ ^ Nat.gcdA m n * r₂ ^ Nat.gcdB m n = x := by
  have hbez : (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
    have h := (Nat.gcd_eq_gcd_ab m n).symm
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  rw [← h₁, ← h₂, ← zpow_natCast x m, ← zpow_natCast x n, ← zpow_mul, ← zpow_mul,
      ← zpow_add, hbez, zpow_one]

/-- Root-free Bézout recovery of `Γ` from `Γ ^ (ℓ + 2) = r₁` and `Γ ^ (ℓ + 4) = r₂` (odd `ℓ`). -/
theorem bezout_recover_gamma {R : Type*} [CommRing R] {ℓ : ℕ} (hodd : Odd ℓ)
    (Γ r₁ r₂ : Rˣ) (h₁ : Γ ^ (ℓ + 2) = r₁) (h₂ : Γ ^ (ℓ + 4) = r₂) :
    r₁ ^ Nat.gcdA (ℓ + 2) (ℓ + 4) * r₂ ^ Nat.gcdB (ℓ + 2) (ℓ + 4) = Γ :=
  bezout_recover_unit (coprime_add_two_add_four hodd) Γ r₁ r₂ h₁ h₂

/-- Root-free Bézout recovery of `β` from `β ^ ℓ = u₁` and `β ^ m = u₂` (`Nat.Coprime m ℓ`). -/
theorem bezout_recover_beta {R : Type*} [CommRing R] {m ℓ : ℕ} (hcop : Nat.Coprime m ℓ)
    (β u₁ u₂ : Rˣ) (h₁ : β ^ ℓ = u₁) (h₂ : β ^ m = u₂) :
    u₁ ^ Nat.gcdA ℓ m * u₂ ^ Nat.gcdB ℓ m = β :=
  bezout_recover_unit hcop.symm β u₁ u₂ h₁ h₂

end BezoutRecovery

section FourFactorCancellation

private lemma prod_fin4_zpow {G : Type*} [CommGroup G] (g : G) (f : Fin 4 → ℤ) :
    (∏ i : Fin 4, g ^ f i) = g ^ (∑ i : Fin 4, f i) := by
  simp [Fin.prod_univ_four, Fin.sum_univ_four, zpow_add]

private lemma zpow_eq_pow_ediv {G : Type*} [CommGroup G] {ℓ : ℕ} {g Γ : G} {z : ℤ}
    (hΓ : Γ = g ^ ℓ) (hdvd : (ℓ : ℤ) ∣ z) : g ^ z = Γ ^ (z / (ℓ : ℤ)) := by
  rw [hΓ, ← zpow_natCast g ℓ, ← zpow_mul, Int.mul_ediv_cancel' hdvd]

/-- Eq. (23.4) four-factor cancellation: multiplying Eq. (23.2) across `i : Fin 4` eliminates
    all unknown `ℓ`-th roots `γP, γQ, γPQ, δ` identically in `Rˣ`. -/
theorem fourFactor_rootFree_eq {R : Type*} [CommRing R] {ℓ : ℕ} (a b : Fin 4 → ℤ)
    (haa : (ℓ : ℤ) ∣ dotProduct a a) (hbb : (ℓ : ℤ) ∣ dotProduct b b)
    (hab : (ℓ : ℤ) ∣ dotProduct a b)
    (γP γQ γPQ ΓP ΓQ ΓPQ δ : Rˣ)
    (hP : ΓP = γP ^ ℓ) (hQ : ΓQ = γQ ^ ℓ) (hPQ : ΓPQ = γPQ ^ ℓ)
    (hδ : δ = γPQ * γP⁻¹ * γQ⁻¹) :
    (∏ i : Fin 4, (γP ^ (a i) ^ 2 * γQ ^ (b i) ^ 2 * δ ^ (a i * b i))) =
      ΓP ^ (dotProduct a a / (ℓ : ℤ)) *
      ΓQ ^ (dotProduct b b / (ℓ : ℤ)) *
      (ΓPQ * ΓP⁻¹ * ΓQ⁻¹) ^ (dotProduct a b / (ℓ : ℤ)) := by
  simp only [Finset.prod_mul_distrib, prod_fin4_zpow]
  have hsum_a : (∑ i : Fin 4, (a i) ^ 2) = dotProduct a a := by
    simp [dotProduct, sq]
  have hsum_b : (∑ i : Fin 4, (b i) ^ 2) = dotProduct b b := by
    simp [dotProduct, sq]
  have hsum_ab : (∑ i : Fin 4, a i * b i) = dotProduct a b := rfl
  have hδpow : ΓPQ * ΓP⁻¹ * ΓQ⁻¹ = δ ^ ℓ := by
    rw [hδ, mul_pow, mul_pow, inv_pow, inv_pow, hP, hQ, hPQ]
  rw [hsum_a, hsum_b, hsum_ab, zpow_eq_pow_ediv hP haa, zpow_eq_pow_ediv hQ hbb,
      zpow_eq_pow_ediv hδpow hab]

/-- Full Eq. (23.2)–(23.4) product in `R` combining net/beta scalars `W i * B i` with the
    four-factor root-free multiplier. -/
theorem fourFactor_eq23_2_product {R : Type*} [CommRing R] {ℓ : ℕ} (a b : Fin 4 → ℤ)
    (haa : (ℓ : ℤ) ∣ dotProduct a a) (hbb : (ℓ : ℤ) ∣ dotProduct b b)
    (hab : (ℓ : ℤ) ∣ dotProduct a b)
    (W B : Fin 4 → R) (γP γQ γPQ ΓP ΓQ ΓPQ δ : Rˣ)
    (hP : ΓP = γP ^ ℓ) (hQ : ΓQ = γQ ^ ℓ) (hPQ : ΓPQ = γPQ ^ ℓ)
    (hδ : δ = γPQ * γP⁻¹ * γQ⁻¹) :
    (∏ i : Fin 4, W i * B i * ((γP ^ (a i) ^ 2 * γQ ^ (b i) ^ 2 * δ ^ (a i * b i) : Rˣ) : R)) =
      (∏ i : Fin 4, W i * B i) *
        ((ΓP ^ (dotProduct a a / (ℓ : ℤ)) * ΓQ ^ (dotProduct b b / (ℓ : ℤ)) *
          (ΓPQ * ΓP⁻¹ * ΓQ⁻¹) ^ (dotProduct a b / (ℓ : ℤ)) : Rˣ) : R) := by
  rw [Finset.prod_mul_distrib]
  congr 1
  have h := congrArg (Units.coeHom R)
    (fourFactor_rootFree_eq a b haa hbb hab γP γQ γPQ ΓP ΓQ ΓPQ δ hP hQ hPQ hδ)
  simpa only [map_prod, Units.coeHom_apply] using h

end FourFactorCancellation
end LHalf2.FourFactorNet
