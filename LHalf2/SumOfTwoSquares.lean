import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Card

/-!
# Sum of Two Squares Equals `-1` Modulo an Odd Prime (Section 23.1)

Formalizes Section 23.1 of the paper:
1. Existence of `a₀, b₀ ∈ ZMod ℓ` with `a₀ ^ 2 + b₀ ^ 2 = -1` for every odd prime `ℓ`,
   via pigeonhole on squares and `-1 - squares`.
2. The deterministic norm-one doubling step in `𝔽_ℓ[i] ≃ ZMod ℓ × ZMod ℓ` for `ℓ ≡ 3 [MOD 4]`:
   given `z` of norm `1` and `c = 2 + z + z⁻¹ ≠ 0`, `(1 + z)^2 = c * z`, and `r = c ^ ((ℓ + 1) / 4)`
   either satisfies `r^2 = c` (producing `z' = (1 + z) / r` of norm `1` with `z'^2 = z`)
   or `r^2 = -c` (producing `w = (1 + z) / r` of norm `-1`, i.e., `w.1^2 + w.2^2 = -1`).
-/

namespace LHalf2

section Existence

private lemma sq_fiber_card_le_two {ℓ : ℕ} [Fact ℓ.Prime] (s : ZMod ℓ) :
    (Finset.univ.filter (fun x : ZMod ℓ => x ^ 2 = s)).card ≤ 2 := by
  by_cases h : ∃ a : ZMod ℓ, a ^ 2 = s
  · rcases h with ⟨a, rfl⟩
    have hsub : Finset.univ.filter (fun x : ZMod ℓ => x ^ 2 = a ^ 2) ⊆ {a, -a} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have h0 : (x - a) * (x + a) = 0 := by linear_combination hx
      rcases mul_eq_zero.mp h0 with h1 | h2
      · simp [sub_eq_zero.mp h1]
      · simp [eq_neg_of_add_eq_zero_left h2]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hemp : Finset.univ.filter (fun x : ZMod ℓ => x ^ 2 = s) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun hx => h ⟨x, hx⟩
    simp [hemp]

private lemma sq_fiber_zero_card {ℓ : ℕ} [Fact ℓ.Prime] :
    (Finset.univ.filter (fun x : ZMod ℓ => x ^ 2 = 0)).card = 1 := by
  have heq : Finset.univ.filter (fun x : ZMod ℓ => x ^ 2 = 0) = {0} := by
    ext x; simp
  rw [heq, Finset.card_singleton]

private lemma two_mul_card_squares_ge {ℓ : ℕ} [Fact ℓ.Prime] :
    ℓ + 1 ≤ 2 * (Finset.univ.image (fun x : ZMod ℓ => x ^ 2)).card := by
  set S : Finset (ZMod ℓ) := Finset.univ.image (fun x : ZMod ℓ => x ^ 2)
  have h0S : (0 : ZMod ℓ) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by ring⟩
  have hpart : (Finset.univ : Finset (ZMod ℓ)).card =
      ∑ s ∈ S, (Finset.univ.filter (fun x : ZMod ℓ => x ^ 2 = s)).card := by
    simpa [S] using
      (Finset.card_eq_sum_card_image (f := fun x : ZMod ℓ => x ^ 2) (s := Finset.univ))
  have hsum :
      ∑ s ∈ S, (Finset.univ.filter (fun x : ZMod ℓ => x ^ 2 = s)).card ≤ 2 * S.card - 1 := by
    rw [← Finset.add_sum_erase _ _ h0S, sq_fiber_zero_card]
    have hrest :
        ∑ s ∈ S.erase 0, (Finset.univ.filter (fun x : ZMod ℓ => x ^ 2 = s)).card ≤
          ∑ _s ∈ S.erase 0, 2 :=
      Finset.sum_le_sum fun s _ => sq_fiber_card_le_two s
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0S] at hrest
    have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, h0S⟩
    omega
  rw [Finset.card_univ, ZMod.card] at hpart
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, h0S⟩
  omega

/-- For every odd prime `ℓ`, there exist `a₀, b₀ : ZMod ℓ` with `a₀ ^ 2 + b₀ ^ 2 = -1`. -/
theorem exists_sq_add_sq_eq_neg_one (ℓ : ℕ) [Fact ℓ.Prime] (_hodd : ℓ ≠ 2) :
    ∃ a₀ b₀ : ZMod ℓ, a₀ ^ 2 + b₀ ^ 2 = -1 := by
  set S₁ : Finset (ZMod ℓ) := Finset.univ.image (fun x : ZMod ℓ => x ^ 2)
  set S₂ : Finset (ZMod ℓ) := S₁.image (fun s => -1 - s)
  have hinj : Function.Injective (fun s : ZMod ℓ => -1 - s) := fun _ _ hxy => by
    linear_combination -hxy
  have hcard2 : S₂.card = S₁.card := Finset.card_image_of_injective S₁ hinj
  have hle : (S₁ ∪ S₂).card ≤ ℓ :=
    (Finset.card_le_univ _).trans_eq (ZMod.card ℓ)
  have h2S : ℓ + 1 ≤ 2 * S₁.card := two_mul_card_squares_ge
  have hcup := Finset.card_union_add_card_inter S₁ S₂
  rcases Finset.card_pos.mp (by omega : 0 < (S₁ ∩ S₂).card) with ⟨t, ht⟩
  rw [Finset.mem_inter] at ht
  rcases Finset.mem_image.mp ht.1 with ⟨a₀, _, ha₀⟩
  rcases Finset.mem_image.mp ht.2 with ⟨s, hs, hts⟩
  rcases Finset.mem_image.mp hs with ⟨b₀, _, hb₀⟩
  exact ⟨a₀, b₀, by linear_combination ha₀ - hts + hb₀⟩

end Existence

section NormOneDoubling

/-- Addition in `𝔽_ℓ[i] ≃ ZMod ℓ × ZMod ℓ`. -/
def gAdd {ℓ : ℕ} (z w : ZMod ℓ × ZMod ℓ) : ZMod ℓ × ZMod ℓ := (z.1 + w.1, z.2 + w.2)

/-- Multiplication in `𝔽_ℓ[i] ≃ ZMod ℓ × ZMod ℓ` (`i^2 = -1`). -/
def gMul {ℓ : ℕ} (z w : ZMod ℓ × ZMod ℓ) : ZMod ℓ × ZMod ℓ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Conjugation `(a, b) ↦ (a, -b)` in `𝔽_ℓ[i]`. -/
def gConj {ℓ : ℕ} (z : ZMod ℓ × ZMod ℓ) : ZMod ℓ × ZMod ℓ := (z.1, -z.2)

/-- Scalar multiplication by `r ∈ ZMod ℓ` in `𝔽_ℓ[i]`. -/
def gScale {ℓ : ℕ} (r : ZMod ℓ) (z : ZMod ℓ × ZMod ℓ) : ZMod ℓ × ZMod ℓ := (r * z.1, r * z.2)

/-- Norm `N(a + bi) = a^2 + b^2` in `𝔽_ℓ[i]`. -/
def gNorm {ℓ : ℕ} (z : ZMod ℓ × ZMod ℓ) : ZMod ℓ := z.1 ^ 2 + z.2 ^ 2

/-- Multiplicative identity `1 = (1, 0)` in `𝔽_ℓ[i]`. -/
def gOne {ℓ : ℕ} : ZMod ℓ × ZMod ℓ := (1, 0)

/-- Imaginary unit `i = (0, 1)` in `𝔽_ℓ[i]`. -/
def gI {ℓ : ℕ} : ZMod ℓ × ZMod ℓ := (0, 1)

/-- For a norm-one element `z`, `c = 2 + z + z⁻¹ = 2 + 2 * z.1` equals `N(1 + z)`. -/
def doublingC {ℓ : ℕ} (z : ZMod ℓ × ZMod ℓ) : ZMod ℓ := 2 + 2 * z.1

lemma gNorm_gI {ℓ : ℕ} : gNorm (gI (ℓ := ℓ)) = 1 := by simp [gNorm, gI]

lemma gMul_gConj {ℓ : ℕ} (z : ZMod ℓ × ZMod ℓ) :
    gMul z (gConj z) = (gNorm z, 0) := by
  ext <;> simp [gMul, gConj, gNorm] <;> ring

lemma gNorm_gScale {ℓ : ℕ} (r : ZMod ℓ) (z : ZMod ℓ × ZMod ℓ) :
    gNorm (gScale r z) = r ^ 2 * gNorm z := by
  simp only [gNorm, gScale]; ring

lemma gMul_gScale_both {ℓ : ℕ} (r : ZMod ℓ) (z w : ZMod ℓ × ZMod ℓ) :
    gMul (gScale r z) (gScale r w) = gScale (r ^ 2) (gMul z w) := by
  ext <;> simp [gMul, gScale] <;> ring

lemma doublingC_eq_trace {ℓ : ℕ} (z : ZMod ℓ × ZMod ℓ) :
    gAdd (2, 0) (gAdd z (gConj z)) = (doublingC z, 0) := by
  ext
  · simp [gAdd, gConj, doublingC]; ring
  · simp [gAdd, gConj]

lemma gNorm_one_add {ℓ : ℕ} {z : ZMod ℓ × ZMod ℓ} (hz : gNorm z = 1) :
    gNorm (gAdd gOne z) = doublingC z := by
  simp only [gNorm, gAdd, gOne, doublingC] at hz ⊢
  linear_combination hz

/-- Fundamental doubling identity `(1 + z)^2 = c * z` for any norm-one `z`. -/
theorem one_add_sq_eq_doublingC_mul {ℓ : ℕ} {z : ZMod ℓ × ZMod ℓ} (hz : gNorm z = 1) :
    gMul (gAdd gOne z) (gAdd gOne z) = gScale (doublingC z) z := by
  simp only [gNorm] at hz
  ext <;> simp only [gMul, gAdd, gOne, gScale, doublingC]
  · linear_combination -hz
  · ring

/-- If `c = r^2 ≠ 0`, then `z' = (1 + z) / r` has norm `1` and satisfies `z'^2 = z`. -/
theorem norm_one_doubling_step {ℓ : ℕ} [Fact ℓ.Prime]
    {z : ZMod ℓ × ZMod ℓ} (hz : gNorm z = 1)
    {r : ZMod ℓ} (hr : r ^ 2 = doublingC z) (hc : doublingC z ≠ 0) :
    let z' := gScale r⁻¹ (gAdd gOne z)
    gNorm z' = 1 ∧ gMul z' z' = z := by
  have hr0 : r ≠ 0 := fun h0 => hc (by rw [← hr, h0, zero_pow two_ne_zero])
  have hr2 : r⁻¹ ^ 2 * doublingC z = 1 := by
    rw [← hr, ← mul_pow, inv_mul_cancel₀ hr0, one_pow]
  refine ⟨by rw [gNorm_gScale, gNorm_one_add hz, hr2], ?_⟩
  rw [gMul_gScale_both, one_add_sq_eq_doublingC_mul hz]
  ext <;> simp only [gScale]
  · linear_combination z.1 * hr2
  · linear_combination z.2 * hr2

/-- If `-c = r^2` with `c ≠ 0`, then `w = (1 + z) / r` has norm `-1`, i.e., `w.1^2 + w.2^2 = -1`. -/
theorem norm_neg_one_of_neg_sq {ℓ : ℕ} [Fact ℓ.Prime]
    {z : ZMod ℓ × ZMod ℓ} (hz : gNorm z = 1)
    {r : ZMod ℓ} (hr : r ^ 2 = -doublingC z) (hc : doublingC z ≠ 0) :
    let w := gScale r⁻¹ (gAdd gOne z)
    gNorm w = -1 ∧ w.1 ^ 2 + w.2 ^ 2 = -1 := by
  have hr0 : r ≠ 0 := fun h0 => hc (neg_eq_zero.mp (by rw [← hr, h0, zero_pow two_ne_zero]))
  have hnorm : gNorm (gScale r⁻¹ (gAdd gOne z)) = -1 := by
    rw [gNorm_gScale, gNorm_one_add hz]
    have hmul : r⁻¹ ^ 2 * (-doublingC z) = 1 := by
      rw [← hr, ← mul_pow, inv_mul_cancel₀ hr0, one_pow]
    linear_combination -hmul
  exact ⟨hnorm, hnorm⟩

/-- For `ℓ ≡ 3 [MOD 4]`, Euler's criterion gives `r = c ^ ((ℓ + 1) / 4)` satisfying
either `r^2 = c` or `r^2 = -c` for every `c ≠ 0` in `ZMod ℓ`. -/
theorem euler_sq_or_neg_sq {ℓ : ℕ} [Fact ℓ.Prime] (hmod : ℓ % 4 = 3)
    {c : ZMod ℓ} (hc : c ≠ 0) :
    let r : ZMod ℓ := c ^ ((ℓ + 1) / 4)
    r ^ 2 = c ∨ r ^ 2 = -c := by
  set k : ℕ := (ℓ + 1) / 4
  have h2k : 2 * (2 * k - 1) = ℓ - 1 := by omega
  have hfermat : (c ^ (2 * k - 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm (2 * k - 1) 2, h2k]
    exact ZMod.pow_card_sub_one_eq_one hc
  have hsq : (c ^ k) ^ 2 = c ^ (2 * k - 1) * c := by
    rw [← pow_mul, ← pow_succ]; congr 1; omega
  have h0 : (c ^ (2 * k - 1) - 1) * (c ^ (2 * k - 1) + 1) = 0 := by linear_combination hfermat
  rcases mul_eq_zero.mp h0 with h1 | h2
  · left; rw [hsq, sub_eq_zero.mp h1, one_mul]
  · right; rw [hsq, eq_neg_of_add_eq_zero_left h2, neg_one_mul]

/-- Complete deterministic step for `ℓ ≡ 3 [MOD 4]`: given norm-one `z` with `c = 2 + z + z⁻¹ ≠ 0`,
`r = c ^ ((ℓ + 1) / 4)` either doubles the order of `z` (giving `z'` with `N(z') = 1`, `z'^2 = z`)
or yields a direct solution `a₀^2 + b₀^2 = -1`. -/
theorem deterministic_doubling_dichotomy {ℓ : ℕ} [Fact ℓ.Prime] (hmod : ℓ % 4 = 3)
    {z : ZMod ℓ × ZMod ℓ} (hz : gNorm z = 1) (hc : doublingC z ≠ 0) :
    let r := doublingC z ^ ((ℓ + 1) / 4)
    let w := gScale r⁻¹ (gAdd gOne z)
    (gNorm w = 1 ∧ gMul w w = z) ∨ (w.1 ^ 2 + w.2 ^ 2 = -1) := by
  rcases euler_sq_or_neg_sq hmod hc with hpos | hneg
  · left; exact norm_one_doubling_step hz hpos hc
  · right; exact (norm_neg_one_of_neg_sq hz hneg hc).2

end NormOneDoubling

end LHalf2
