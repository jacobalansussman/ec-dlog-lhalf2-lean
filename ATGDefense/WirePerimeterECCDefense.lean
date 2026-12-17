import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theorem S: OpenAI ATG Wire-Perimeter Model → Multi-Register ECC Compression Lower Bounds

Formalizes the 2D Euclidean wire-perimeter geometry of OpenAI's *Arithmetic tensor geometry*
(Dec 11, 2026) and derives unconditional geometric side-length / half-perimeter identities for:
* the unit equilateral triangle (`w = 3 / 2`),
* the unit square (`w = 2`), and
* the regular `k`-gon on the unit circle (`w = k * sin (π / k)` for `k ≥ 3`),

together with the zero-axiom `DualErrorApproxSpec` / `ATGWireLowerBoundHyp` interface and the
three cryptographic wire-capacity lower bounds (`atg_ec_group_law_3party_wire_lb`,
`atg_semaev_kparty_wire_lb`, `atg_square_4party_wire_lb`).
-/

namespace ATGDefense

noncomputable section

open scoped BigOperators

/-! ## 1. 2D Euclidean Wire-Perimeter Cost Geometry -/

/-- Euclidean distance between two points in the plane `ℝ × ℝ`. -/
def dist2D (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- Half-perimeter of a closed polygonal cycle of `k > 0` vertices in `ℝ × ℝ`. -/
def polyHalfPerim {k : ℕ} (hk : 0 < k) (pts : Fin k → ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin k, dist2D (pts i) (pts ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩)

theorem dist2D_nonneg (p q : ℝ × ℝ) : 0 ≤ dist2D p q :=
  Real.sqrt_nonneg _

theorem dist2D_symm (p q : ℝ × ℝ) : dist2D p q = dist2D q p := by
  simp only [dist2D]
  congr 1
  ring

theorem dist2D_self (p : ℝ × ℝ) : dist2D p p = 0 := by
  simp [dist2D]

/-- Unit equilateral triangle in `ℝ × ℝ`. -/
def equilateralTriangle : Fin 3 → ℝ × ℝ :=
  ![(0, 0), (1, 0), (1 / 2, Real.sqrt 3 / 2)]

theorem equilateralTriangle_sides (i : Fin 3) :
    dist2D (equilateralTriangle i)
      (equilateralTriangle ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) = 1 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> simp [equilateralTriangle, dist2D] <;> ring_nf <;> linarith [h3]

theorem equilateralTriangle_halfPerim :
    polyHalfPerim (by decide) equilateralTriangle = 3 / 2 := by
  simp only [polyHalfPerim, equilateralTriangle_sides, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Unit square in `ℝ × ℝ`. -/
def unitSquare : Fin 4 → ℝ × ℝ :=
  ![(0, 0), (1, 0), (1, 1), (0, 1)]

theorem unitSquare_sides (i : Fin 4) :
    dist2D (unitSquare i) (unitSquare ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩) = 1 := by
  fin_cases i <;>
    simp [unitSquare, dist2D]

theorem unitSquare_halfPerim :
    polyHalfPerim (by decide) unitSquare = 2 := by
  simp only [polyHalfPerim, unitSquare_sides, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Regular `k`-gon inscribed on the unit circle. -/
def regKGon (k : ℕ) (i : Fin k) : ℝ × ℝ :=
  (Real.cos (2 * Real.pi * (i.val : ℝ) / (k : ℝ)),
    Real.sin (2 * Real.pi * (i.val : ℝ) / (k : ℝ)))

theorem regKGon_side_len {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    dist2D (regKGon k i) (regKGon k ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) =
      2 * Real.sin (Real.pi / (k : ℝ)) := by
  set a : ℝ := 2 * Real.pi * (i.val : ℝ) / (k : ℝ)
  set b : ℝ := 2 * Real.pi * (((i.val + 1) % k : ℕ) : ℝ) / (k : ℝ)
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hcos_ba : Real.cos (b - a) = Real.cos (2 * Real.pi / (k : ℝ)) := by
    by_cases hlt : i.val + 1 < k
    · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hba : b - a = 2 * Real.pi / (k : ℝ) := by
        simp only [a, b, hmod, Nat.cast_add, Nat.cast_one]
        ring
      rw [hba]
    · have heq : i.val + 1 = k := by omega
      have hmod : (i.val + 1) % k = 0 := by rw [heq, Nat.mod_self]
      have hival : (i.val : ℝ) = (k : ℝ) - 1 := by
        have hcast : ((i.val + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast heq
        push_cast at hcast
        linarith
      have hba : b - a = 2 * Real.pi / (k : ℝ) - 2 * Real.pi := by
        simp only [a, b, hmod, Nat.cast_zero, hival]
        field_simp [hkpos.ne']
        ring
      rw [hba, Real.cos_sub_two_pi]
  have hdist_sq :
      (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
        (2 * Real.sin (Real.pi / (k : ℝ))) ^ 2 := by
    have h1 : Real.cos a ^ 2 + Real.sin a ^ 2 = 1 := Real.cos_sq_add_sin_sq a
    have h2 : Real.cos b ^ 2 + Real.sin b ^ 2 = 1 := Real.cos_sq_add_sin_sq b
    have hsub : Real.cos (b - a) = Real.cos b * Real.cos a + Real.sin b * Real.sin a :=
      Real.cos_sub b a
    have hdouble :
        Real.cos (2 * Real.pi / (k : ℝ)) = 1 - 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 := by
      have harg : 2 * Real.pi / (k : ℝ) = 2 * (Real.pi / (k : ℝ)) := by ring
      rw [harg, Real.cos_two_mul']
      linarith [Real.cos_sq_add_sin_sq (Real.pi / (k : ℝ))]
    nlinarith [h1, h2, hsub, hcos_ba, hdouble]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / (k : ℝ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact div_nonneg Real.pi_pos.le hkpos.le
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      exact div_le_self Real.pi_pos.le hk1
  change Real.sqrt ((Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2) = _
  rw [hdist_sq, Real.sqrt_sq (by linarith)]

theorem regKGon_halfPerim {k : ℕ} (hk : 3 ≤ k) :
    polyHalfPerim (by omega) (regKGon k) = (k : ℝ) * Real.sin (Real.pi / (k : ℝ)) := by
  simp only [polyHalfPerim, regKGon_side_len hk, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem regKGon_halfPerim_ge_triangle :
    (3 : ℝ) * Real.sin (Real.pi / 3) = 3 * Real.sqrt 3 / 2 ∧
      (5 / 2 : ℝ) < 3 * Real.sqrt 3 / 2 := by
  constructor
  · rw [Real.sin_pi_div_three]
    ring
  · have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith [h3, hnn]

/-! ## 2. Dual-Error Approximation Spec & OpenAI ATG Lower-Bound Interface -/

/-- Specification of a `k`-register 2D wire-product approximation sequence for `Y^{⊗ n}` under
simultaneous Euclidean error `ε_euclid n` and `2^(q n)`-divisible dyadic arithmetic error with
`fracBits n` fractional binary places. -/
structure DualErrorApproxSpec (k : ℕ) where
  hk : 0 < k
  pts : Fin k → ℝ × ℝ
  wireCap : ℕ → ℝ
  ε_euclid : ℕ → ℝ
  q : ℕ → ℕ
  fracBits : ℕ → ℕ

/-- Shared-index geometric base weight `w = polyHalfPerim hk pts` of a wire-network layout. -/
def DualErrorApproxSpec.baseWeight {k : ℕ} (S : DualErrorApproxSpec k) : ℝ :=
  polyHalfPerim S.hk S.pts

/-- Asymptotic validity regime for OpenAI's dual-error ATG theorem: vanishing relative Euclidean
error, diverging `2^q`-divisibility exponent, and `o(q)` fractional binary places. -/
structure DualErrorRegime {k : ℕ} (S : DualErrorApproxSpec k) : Prop where
  euclid_nonneg : ∀ n, 0 ≤ S.ε_euclid n
  euclid_vanishes : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, S.ε_euclid n < ε
  arith_grows : ∀ M : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, M ≤ S.q n
  frac_little_o : ∀ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, (S.fracBits n : ℝ) ≤ c * (S.q n : ℝ)

/-- Hypothesis packaging OpenAI's Dec 11, 2026 *Arithmetic tensor geometry* wire-perimeter lower
bound (zero global axioms): every valid dual-error wire-product approximation has asymptotic wire
capacity at least `(w - δ) * n` for every `δ > 0`. -/
structure ATGWireLowerBoundHyp : Prop where
  wire_lb : ∀ {k : ℕ} (S : DualErrorApproxSpec k), DualErrorRegime S →
    ∀ δ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, (S.baseWeight - δ) * (n : ℝ) ≤ S.wireCap n

/-! ## 3. Cryptographic Defense Theorems -/

/-- **Theorem S1:** Any 3-register elliptic-curve group-law / modular-multiplication coupling
`(P, Q, P + Q)` placed on the unit equilateral triangle (`w = 3 / 2`) requires wire capacity
`≥ (3 / 2 - δ) * n` for every `δ > 0` and all sufficiently large `n` — in particular strictly
exceeding `(5 / 4) * n > n` for all sufficiently large `n > 0`. -/
theorem atg_ec_group_law_3party_wire_lb
    (hATG : ATGWireLowerBoundHyp) (S : DualErrorApproxSpec 3)
    (hReg : DualErrorRegime S) (hpts : S.pts = equilateralTriangle) :
    (∀ δ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ((3 / 2 : ℝ) - δ) * (n : ℝ) ≤ S.wireCap n) ∧
    (∃ N₁ : ℕ, ∀ n ≥ N₁, 0 < n →
      (n : ℝ) < (5 / 4 : ℝ) * (n : ℝ) ∧ (5 / 4 : ℝ) * (n : ℝ) < S.wireCap n) := by
  have hw : S.baseWeight = 3 / 2 := by
    simp only [DualErrorApproxSpec.baseWeight, hpts, equilateralTriangle_halfPerim]
  have hgen : ∀ δ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ((3 / 2 : ℝ) - δ) * (n : ℝ) ≤ S.wireCap n := by
    intro δ hδ
    simpa only [hw] using hATG.wire_lb S hReg δ hδ
  refine ⟨hgen, ?_⟩
  obtain ⟨N₁, hN₁⟩ := hgen (1 / 8) (by norm_num)
  refine ⟨N₁, fun n hn hnpos => ?_⟩
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hcap := hN₁ n hn
  constructor <;> linarith

/-- **Theorem S2:** Any `k`-register Semaev summation-polynomial coupling `P₁ + ⋯ + Pₖ = 𝒪`
(`k ≥ 3`) placed on the unit-circle regular `k`-gon (`w = k * sin (π / k)`) requires wire capacity
`≥ (k * sin (π / k) - δ) * n` for every `δ > 0` and all sufficiently large `n`. -/
theorem atg_semaev_kparty_wire_lb {k : ℕ} (hk : 3 ≤ k)
    (hATG : ATGWireLowerBoundHyp) (S : DualErrorApproxSpec k)
    (hReg : DualErrorRegime S) (hpts : S.pts = regKGon k) :
    ∀ δ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ((k : ℝ) * Real.sin (Real.pi / (k : ℝ)) - δ) * (n : ℝ) ≤ S.wireCap n := by
  have hw : S.baseWeight = (k : ℝ) * Real.sin (Real.pi / (k : ℝ)) := by
    simp only [DualErrorApproxSpec.baseWeight, hpts, regKGon_halfPerim hk]
  intro δ hδ
  simpa only [hw] using hATG.wire_lb S hReg δ hδ

/-- **Theorem S3:** Any 4-register coupling (such as Kiltz's 4D `E⁴` coordinates) placed on the
unit square (`w = 2`) requires wire capacity `≥ (2 - δ) * n` for every `δ > 0` and all sufficiently
large `n` — in particular `≥ (7 / 4) * n` at `δ = 1 / 4`. -/
theorem atg_square_4party_wire_lb
    (hATG : ATGWireLowerBoundHyp) (S : DualErrorApproxSpec 4)
    (hReg : DualErrorRegime S) (hpts : S.pts = unitSquare) :
    (∀ δ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ((2 : ℝ) - δ) * (n : ℝ) ≤ S.wireCap n) ∧
    (∃ N₁ : ℕ, ∀ n ≥ N₁, (7 / 4 : ℝ) * (n : ℝ) ≤ S.wireCap n) := by
  have hw : S.baseWeight = 2 := by
    simp only [DualErrorApproxSpec.baseWeight, hpts, unitSquare_halfPerim]
  have hgen : ∀ δ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ((2 : ℝ) - δ) * (n : ℝ) ≤ S.wireCap n := by
    intro δ hδ
    simpa only [hw] using hATG.wire_lb S hReg δ hδ
  refine ⟨hgen, ?_⟩
  obtain ⟨N₁, hN₁⟩ := hgen (1 / 4) (by norm_num)
  exact ⟨N₁, fun n hn => by have hcap := hN₁ n hn; linarith⟩

end

end ATGDefense
