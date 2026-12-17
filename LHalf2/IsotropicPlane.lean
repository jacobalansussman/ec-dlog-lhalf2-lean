import LHalf2.SumOfTwoSquares
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Matrix.Basic

/-!
# Isotropic Plane Family `V_X ⊂ 𝔽_ℓ^4` (Section 16)

Formalizes Section 16 of `papers/2612.03048v1.txt` (lines 1909–1933):
- Basis `e₁, e₂, d₁, d₂ ∈ (Fin 4 → ZMod ℓ)` from `a₀^2 + b₀^2 = -1`,
- Isotropic plane `planeV a₀ b₀ X = span {uVec a₀ b₀ X, vVec a₀ b₀ X}`,
- All 10 dot-product relations and the dual-basis expansion,
- Linear independence, `finrank = 2`, self-orthogonality `V_X = V_X⊥`, disjointness `V_X ∩ V_{X'} = ⊥`,
- Group evaluation `u(x)P = e₁ P + d₂ Q`, `v(x)P = e₂ P - d₁ Q` when `ℓ • P = 0` and `x • P = Q`.
-/

namespace LHalf2

section BasisAndPlane

variable {ℓ : ℕ}

def e₁ (a₀ b₀ : ZMod ℓ) : Fin 4 → ZMod ℓ := ![1, 0, a₀, b₀]
def e₂ (a₀ b₀ : ZMod ℓ) : Fin 4 → ZMod ℓ := ![0, 1, -b₀, a₀]
def d₁ (a₀ b₀ : ZMod ℓ) : Fin 4 → ZMod ℓ := (2 : ZMod ℓ)⁻¹ • ![1, 0, -a₀, -b₀]
def d₂ (a₀ b₀ : ZMod ℓ) : Fin 4 → ZMod ℓ := (2 : ZMod ℓ)⁻¹ • ![0, 1, b₀, -a₀]

def uVec (a₀ b₀ X : ZMod ℓ) : Fin 4 → ZMod ℓ := e₁ a₀ b₀ + X • d₂ a₀ b₀
def vVec (a₀ b₀ X : ZMod ℓ) : Fin 4 → ZMod ℓ := e₂ a₀ b₀ - X • d₁ a₀ b₀

def planeV (a₀ b₀ X : ZMod ℓ) : Submodule (ZMod ℓ) (Fin 4 → ZMod ℓ) :=
  Submodule.span (ZMod ℓ) {uVec a₀ b₀ X, vVec a₀ b₀ X}

lemma two_ne_zero_zmod [Fact ℓ.Prime] (hodd : ℓ ≠ 2) : (2 : ZMod ℓ) ≠ 0 := by
  intro h
  have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h)
  exact hodd ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) Nat.prime_two).mp hdvd)

private lemma two_mul_inv_zmod [Fact ℓ.Prime] (hodd : ℓ ≠ 2) :
    (2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ = 1 :=
  mul_inv_cancel₀ (two_ne_zero_zmod hodd)

lemma dot_e₁_e₁ {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) : e₁ a₀ b₀ ⬝ᵥ e₁ a₀ b₀ = 0 := by
  simp [e₁, dotProduct, Fin.sum_univ_four]; linear_combination hab
lemma dot_e₂_e₂ {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) : e₂ a₀ b₀ ⬝ᵥ e₂ a₀ b₀ = 0 := by
  simp [e₂, dotProduct, Fin.sum_univ_four]; linear_combination hab
lemma dot_e₁_e₂ (a₀ b₀ : ZMod ℓ) : e₁ a₀ b₀ ⬝ᵥ e₂ a₀ b₀ = 0 := by
  simp [e₁, e₂, dotProduct, Fin.sum_univ_four]; ring
lemma dot_d₁_d₁ {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) : d₁ a₀ b₀ ⬝ᵥ d₁ a₀ b₀ = 0 := by
  simp [d₁, dotProduct, Fin.sum_univ_four]; linear_combination (2 : ZMod ℓ)⁻¹ ^ 2 * hab
lemma dot_d₂_d₂ {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) : d₂ a₀ b₀ ⬝ᵥ d₂ a₀ b₀ = 0 := by
  simp [d₂, dotProduct, Fin.sum_univ_four]; linear_combination (2 : ZMod ℓ)⁻¹ ^ 2 * hab
lemma dot_d₁_d₂ (a₀ b₀ : ZMod ℓ) : d₁ a₀ b₀ ⬝ᵥ d₂ a₀ b₀ = 0 := by
  simp [d₁, d₂, dotProduct, Fin.sum_univ_four]; ring
lemma dot_e₁_d₁ [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) :
    e₁ a₀ b₀ ⬝ᵥ d₁ a₀ b₀ = 1 := by
  have h2 := two_mul_inv_zmod hodd
  simp [e₁, d₁, dotProduct, Fin.sum_univ_four]; linear_combination -(2 : ZMod ℓ)⁻¹ * hab + h2
lemma dot_e₂_d₂ [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) :
    e₂ a₀ b₀ ⬝ᵥ d₂ a₀ b₀ = 1 := by
  have h2 := two_mul_inv_zmod hodd
  simp [e₂, d₂, dotProduct, Fin.sum_univ_four]; linear_combination -(2 : ZMod ℓ)⁻¹ * hab + h2
lemma dot_e₁_d₂ (a₀ b₀ : ZMod ℓ) : e₁ a₀ b₀ ⬝ᵥ d₂ a₀ b₀ = 0 := by
  simp [e₁, d₂, dotProduct, Fin.sum_univ_four]; ring
lemma dot_e₂_d₁ (a₀ b₀ : ZMod ℓ) : e₂ a₀ b₀ ⬝ᵥ d₁ a₀ b₀ = 0 := by
  simp [e₂, d₁, dotProduct, Fin.sum_univ_four]; ring

/-- The spanning vectors `u(X)` and `v(X)` have vanishing Gram matrix. -/
theorem uVec_vVec_dot {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (X : ZMod ℓ) :
    uVec a₀ b₀ X ⬝ᵥ uVec a₀ b₀ X = 0 ∧
    vVec a₀ b₀ X ⬝ᵥ vVec a₀ b₀ X = 0 ∧
    uVec a₀ b₀ X ⬝ᵥ vVec a₀ b₀ X = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [uVec, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dot_e₁_e₁ hab, dot_e₁_d₂, dot_d₂_d₂ hab, dotProduct_comm (d₂ a₀ b₀)]; ring
  · simp only [vVec, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dot_e₂_e₂ hab, dot_e₂_d₁, dot_d₁_d₁ hab, dotProduct_comm (d₁ a₀ b₀)]; ring
  · simp only [uVec, vVec, add_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dot_e₁_e₂, dot_d₁_d₂, dotProduct_comm (d₂ a₀ b₀)]
    have hsym : e₁ a₀ b₀ ⬝ᵥ d₁ a₀ b₀ = e₂ a₀ b₀ ⬝ᵥ d₂ a₀ b₀ := by
      simp [e₁, e₂, d₁, d₂, dotProduct, Fin.sum_univ_four]; ring
    linear_combination -X * hsym

/-- Dual-basis expansion of any vector `w : Fin 4 → ZMod ℓ` in `(e₁, e₂, d₁, d₂)`. -/
lemma dual_basis_expansion [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {a₀ b₀ : ZMod ℓ}
    (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (w : Fin 4 → ZMod ℓ) :
    w = (w ⬝ᵥ d₁ a₀ b₀) • e₁ a₀ b₀ + (w ⬝ᵥ d₂ a₀ b₀) • e₂ a₀ b₀ +
        (w ⬝ᵥ e₁ a₀ b₀) • d₁ a₀ b₀ + (w ⬝ᵥ e₂ a₀ b₀) • d₂ a₀ b₀ := by
  have h2 := two_mul_inv_zmod hodd
  funext i
  fin_cases i <;> simp [e₁, e₂, d₁, d₂, dotProduct, Fin.sum_univ_four]
  · linear_combination -w 0 * h2
  · linear_combination -w 1 * h2
  · linear_combination 2 * (2 : ZMod ℓ)⁻¹ * w 2 * hab - w 2 * h2
  · linear_combination 2 * (2 : ZMod ℓ)⁻¹ * w 3 * hab - w 3 * h2

private lemma uv_dot_d [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {a₀ b₀ : ZMod ℓ}
    (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (X : ZMod ℓ) :
    uVec a₀ b₀ X ⬝ᵥ d₁ a₀ b₀ = 1 ∧ uVec a₀ b₀ X ⬝ᵥ d₂ a₀ b₀ = 0 ∧
    vVec a₀ b₀ X ⬝ᵥ d₁ a₀ b₀ = 0 ∧ vVec a₀ b₀ X ⬝ᵥ d₂ a₀ b₀ = 1 :=
  ⟨by simp [uVec, add_dotProduct, smul_dotProduct, dot_e₁_d₁ hodd hab,
      dotProduct_comm (d₂ a₀ b₀), dot_d₁_d₂],
   by simp [uVec, add_dotProduct, smul_dotProduct, dot_e₁_d₂, dot_d₂_d₂ hab],
   by simp [vVec, sub_dotProduct, smul_dotProduct, dot_e₂_d₁, dot_d₁_d₁ hab],
   by simp [vVec, sub_dotProduct, smul_dotProduct, dot_e₂_d₂ hodd hab, dot_d₁_d₂]⟩

private lemma uv_dot_e [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {a₀ b₀ : ZMod ℓ}
    (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (X : ZMod ℓ) :
    uVec a₀ b₀ X ⬝ᵥ e₁ a₀ b₀ = 0 ∧ uVec a₀ b₀ X ⬝ᵥ e₂ a₀ b₀ = X ∧
    vVec a₀ b₀ X ⬝ᵥ e₁ a₀ b₀ = -X ∧ vVec a₀ b₀ X ⬝ᵥ e₂ a₀ b₀ = 0 :=
  ⟨by simp [uVec, add_dotProduct, smul_dotProduct, dot_e₁_e₁ hab,
      dotProduct_comm (d₂ a₀ b₀), dot_e₁_d₂],
   by simp [uVec, add_dotProduct, smul_dotProduct, dot_e₁_e₂,
      dotProduct_comm (d₂ a₀ b₀), dot_e₂_d₂ hodd hab],
   by simp [vVec, sub_dotProduct, smul_dotProduct, dotProduct_comm (e₂ a₀ b₀), dot_e₁_e₂,
      dotProduct_comm (d₁ a₀ b₀), dot_e₁_d₁ hodd hab],
   by simp [vVec, sub_dotProduct, smul_dotProduct, dot_e₂_e₂ hab,
      dotProduct_comm (d₁ a₀ b₀), dot_e₂_d₁]⟩

/-- The pair `![uVec X, vVec X]` is linearly independent over `ZMod ℓ`. -/
theorem planeV_linearIndependent [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {a₀ b₀ : ZMod ℓ}
    (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (X : ZMod ℓ) :
    LinearIndependent (ZMod ℓ) ![uVec a₀ b₀ X, vVec a₀ b₀ X] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • uVec a₀ b₀ X + g 1 • vVec a₀ b₀ X = 0 := by simpa [Fin.sum_univ_two] using hg
  rcases uv_dot_d hodd hab X with ⟨hu1, hu2, hv1, hv2⟩
  have h0 : g 0 = 0 := by
    have hd := congrArg (· ⬝ᵥ d₁ a₀ b₀) hsum
    simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul,
      hu1, hv1, mul_one, mul_zero, add_zero] at hd; exact hd
  have h1 : g 1 = 0 := by
    have hd := congrArg (· ⬝ᵥ d₂ a₀ b₀) hsum
    simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul,
      hu2, hv2, mul_one, mul_zero, zero_add] at hd; exact hd
  intro i; fin_cases i <;> assumption

/-- `planeV X` has dimension `2` over `ZMod ℓ`. -/
theorem planeV_finrank [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {a₀ b₀ : ZMod ℓ}
    (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (X : ZMod ℓ) :
    Module.finrank (ZMod ℓ) (planeV a₀ b₀ X) = 2 := by
  have hrange : Set.range ![uVec a₀ b₀ X, vVec a₀ b₀ X] = {uVec a₀ b₀ X, vVec a₀ b₀ X} := by
    ext z; simp [or_comm]
  rw [planeV, ← hrange, finrank_span_eq_card (planeV_linearIndependent hodd hab X)]; simp

lemma mem_planeV_iff [Fact ℓ.Prime] {a₀ b₀ X : ZMod ℓ} (w : Fin 4 → ZMod ℓ) :
    w ∈ planeV a₀ b₀ X ↔ ∃ α β : ZMod ℓ, w = α • uVec a₀ b₀ X + β • vVec a₀ b₀ X := by
  rw [planeV, Submodule.mem_span_pair]
  exact ⟨fun ⟨α, β, h⟩ => ⟨α, β, h.symm⟩, fun ⟨α, β, h⟩ => ⟨α, β, h.symm⟩⟩

/-- Self-orthogonality `V_X = V_X⊥`. -/
theorem planeV_self_orthogonal [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {a₀ b₀ : ZMod ℓ}
    (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (X : ZMod ℓ) (w : Fin 4 → ZMod ℓ) :
    w ∈ planeV a₀ b₀ X ↔ ∀ z ∈ planeV a₀ b₀ X, w ⬝ᵥ z = 0 := by
  constructor
  · intro hw z hz
    rcases (mem_planeV_iff w).mp hw with ⟨α, β, rfl⟩
    rcases (mem_planeV_iff z).mp hz with ⟨γ, δ, rfl⟩
    rcases uVec_vVec_dot hab X with ⟨huu, hvv, huv⟩
    have hvu : vVec a₀ b₀ X ⬝ᵥ uVec a₀ b₀ X = 0 := by rw [dotProduct_comm, huv]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, huu, hvv, huv, hvu]; ring
  · intro horth
    have hu : w ⬝ᵥ uVec a₀ b₀ X = 0 := horth _ (Submodule.subset_span (by simp))
    have hv : w ⬝ᵥ vVec a₀ b₀ X = 0 := horth _ (Submodule.subset_span (by simp))
    have he1 : w ⬝ᵥ e₁ a₀ b₀ = -(X * (w ⬝ᵥ d₂ a₀ b₀)) := by
      simp only [uVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at hu; linear_combination hu
    have he2 : w ⬝ᵥ e₂ a₀ b₀ = X * (w ⬝ᵥ d₁ a₀ b₀) := by
      simp only [vVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hv; linear_combination hv
    rw [mem_planeV_iff]
    refine ⟨w ⬝ᵥ d₁ a₀ b₀, w ⬝ᵥ d₂ a₀ b₀, ?_⟩
    conv_lhs => rw [dual_basis_expansion hodd hab w, he1, he2]
    funext i; simp only [uVec, vVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Distinct planes `V_X` and `V_{X'}` intersect trivially. -/
theorem planeV_disjoint [Fact ℓ.Prime] (hodd : ℓ ≠ 2) {a₀ b₀ : ZMod ℓ}
    (hab : a₀ ^ 2 + b₀ ^ 2 = -1) {X X' : ZMod ℓ} (hX : X ≠ X') :
    planeV a₀ b₀ X ⊓ planeV a₀ b₀ X' = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w ⟨hwX, hwX'⟩
  rcases (mem_planeV_iff w).mp hwX with ⟨α, β, h1⟩
  rcases (mem_planeV_iff w).mp hwX' with ⟨α', β', h2⟩
  have heq := h1.symm.trans h2
  rcases uv_dot_d hodd hab X with ⟨hu1, hu2, hv1, hv2⟩
  rcases uv_dot_d hodd hab X' with ⟨hu1', hu2', hv1', hv2'⟩
  rcases uv_dot_e hodd hab X with ⟨hue1, hue2, hve1, hve2⟩
  rcases uv_dot_e hodd hab X' with ⟨hue1', hue2', hve1', hve2'⟩
  have hα : α = α' := by
    have hd := congrArg (· ⬝ᵥ d₁ a₀ b₀) heq
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hu1, hv1, hu1', hv1',
      mul_one, mul_zero, add_zero] at hd; exact hd
  have hβ : β = β' := by
    have hd := congrArg (· ⬝ᵥ d₂ a₀ b₀) heq
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hu2, hv2, hu2', hv2',
      mul_one, mul_zero, zero_add] at hd; exact hd
  have hβ0 : β = 0 := by
    have hd := congrArg (· ⬝ᵥ e₁ a₀ b₀) heq
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hue1, hve1, hue1', hve1'] at hd
    exact (mul_eq_zero.mp (by rw [← hβ] at hd; linear_combination -hd : β * (X - X') = 0)).resolve_right
      (sub_ne_zero.mpr hX)
  have hα0 : α = 0 := by
    have hd := congrArg (· ⬝ᵥ e₂ a₀ b₀) heq
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hue2, hve2, hue2', hve2'] at hd
    exact (mul_eq_zero.mp (by rw [← hα] at hd; linear_combination hd : α * (X - X') = 0)).resolve_right
      (sub_ne_zero.mpr hX)
  rw [h1, hα0, hβ0, zero_smul, zero_smul, add_zero]

end BasisAndPlane

section GroupEvaluation

private lemma zmod_natCast_val_smul {ℓ : ℕ} [NeZero ℓ] {E : Type*} [AddCommGroup E]
    {P : E} (hP : ℓ • P = 0) (n : ℕ) : ((n : ZMod ℓ).val) • P = n • P := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n ℓ, add_nsmul, mul_nsmul, hP, smul_zero, zero_add]

private lemma zmod_add_val_smul {ℓ : ℕ} [NeZero ℓ] {E : Type*} [AddCommGroup E]
    {P : E} (hP : ℓ • P = 0) (a b : ZMod ℓ) : (a + b).val • P = a.val • P + b.val • P := by
  have hcast : ((a.val + b.val : ℕ) : ZMod ℓ) = a + b := by push_cast; simp
  rw [← hcast, zmod_natCast_val_smul hP, add_nsmul]

private lemma zmod_sub_val_smul {ℓ : ℕ} [NeZero ℓ] {E : Type*} [AddCommGroup E]
    {P : E} (hP : ℓ • P = 0) (a b : ZMod ℓ) : (a - b).val • P = a.val • P - b.val • P :=
  eq_sub_of_add_eq (by rw [← zmod_add_val_smul hP, sub_add_cancel])

private lemma zmod_mul_val_smul {ℓ : ℕ} [NeZero ℓ] {E : Type*} [AddCommGroup E]
    {P : E} (hP : ℓ • P = 0) (a b : ZMod ℓ) : (a * b).val • P = a.val • (b.val • P) := by
  have hcast : ((a.val * b.val : ℕ) : ZMod ℓ) = a * b := by push_cast; simp
  rw [← hcast, zmod_natCast_val_smul hP, mul_nsmul']

/-- Group evaluation of `u(x)` and `v(x)` using only the inputs `P` and `Q = x • P`. -/
theorem uVec_vVec_group_eval {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [AddCommGroup E]
    (a₀ b₀ : ZMod ℓ) {P Q : E} (hP : ℓ • P = 0) {x : ℕ} (hQ : x • P = Q) :
    (fun i => (uVec a₀ b₀ (x : ZMod ℓ) i).val • P) =
      (fun i => (e₁ a₀ b₀ i).val • P + (d₂ a₀ b₀ i).val • Q) ∧
    (fun i => (vVec a₀ b₀ (x : ZMod ℓ) i).val • P) =
      (fun i => (e₂ a₀ b₀ i).val • P - (d₁ a₀ b₀ i).val • Q) := by
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · simp only [uVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [zmod_add_val_smul hP, mul_comm (x : ZMod ℓ), zmod_mul_val_smul hP,
      zmod_natCast_val_smul hP, hQ]
  · simp only [vVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [zmod_sub_val_smul hP, mul_comm (x : ZMod ℓ), zmod_mul_val_smul hP,
      zmod_natCast_val_smul hP, hQ]

end GroupEvaluation

end LHalf2
