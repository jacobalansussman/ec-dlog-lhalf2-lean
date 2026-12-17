import LHalf2.ExactSumTM
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Theorem L: `secp256k1` `D = -3` CM Single-Sum 2D Collapse on `E²`
Unconditional 2D CM collapse for `secp256k1` (`j = 0`, `End(E) ≅ ℤ[ω]`, `ω² + ω + 1 = 0`)
with zero Engine A, zero `FourfoldSumBridge`, and zero 4D abelian schemes:
(1) `EisInt` (`ℤ[ω]`), conjugation, norm, `μ₆`; (2) 2D Hermitian matrix `hermMat`;
(3) `μ₆`/row-swap invariant `(invA, invB)` & exact `ZMod ℓ` recovery; (4) `L[1/2, 2]` rate.
-/

namespace LHalf2CompactV3.Secp256k1CMCollapse

/-! ### 1. Eisenstein Integer Ring `ℤ[ω]` (`ω² + ω + 1 = 0`) -/

/-- Eisenstein integer `a + b ω ∈ ℤ[ω]` where `ω² + ω + 1 = 0`. -/
@[ext] structure EisInt where
  a : ℤ
  b : ℤ
deriving DecidableEq

namespace EisInt

instance : Zero EisInt := ⟨⟨0, 0⟩⟩
instance : One EisInt := ⟨⟨1, 0⟩⟩
instance : Add EisInt := ⟨fun z w => ⟨z.a + w.a, z.b + w.b⟩⟩
instance : Neg EisInt := ⟨fun z => ⟨-z.a, -z.b⟩⟩
instance : Mul EisInt := ⟨fun z w => ⟨z.a * w.a - z.b * w.b, z.a * w.b + z.b * w.a - z.b * w.b⟩⟩

@[simp] lemma zero_a : (0 : EisInt).a = 0 := rfl
@[simp] lemma zero_b : (0 : EisInt).b = 0 := rfl
@[simp] lemma one_a : (1 : EisInt).a = 1 := rfl
@[simp] lemma one_b : (1 : EisInt).b = 0 := rfl
@[simp] lemma add_a (z w : EisInt) : (z + w).a = z.a + w.a := rfl
@[simp] lemma add_b (z w : EisInt) : (z + w).b = z.b + w.b := rfl
@[simp] lemma neg_a (z : EisInt) : (-z).a = -z.a := rfl
@[simp] lemma neg_b (z : EisInt) : (-z).b = -z.b := rfl
@[simp] lemma mul_a (z w : EisInt) : (z * w).a = z.a * w.a - z.b * w.b := rfl
@[simp] lemma mul_b (z w : EisInt) : (z * w).b = z.a * w.b + z.b * w.a - z.b * w.b := rfl

instance : CommRing EisInt where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp <;> ring
  neg_add_cancel _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

@[simp] lemma sub_a (z w : EisInt) : (z - w).a = z.a - w.a := by rw [sub_eq_add_neg]; simp; ring
@[simp] lemma sub_b (z w : EisInt) : (z - w).b = z.b - w.b := by rw [sub_eq_add_neg]; simp; ring

/-- Primitive cube root of unity `ω ∈ ℤ[ω]`, conjugation, and norm `N(a + b ω) = a² - a b + b²`. -/
def omega : EisInt := ⟨0, 1⟩
def conj (z : EisInt) : EisInt := ⟨z.a - z.b, -z.b⟩
def norm (z : EisInt) : ℤ := z.a ^ 2 - z.a * z.b + z.b ^ 2

theorem omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by rw [sq]; ext <;> simp [omega]
@[simp] lemma conj_a (z : EisInt) : (conj z).a = z.a - z.b := rfl
@[simp] lemma conj_b (z : EisInt) : (conj z).b = -z.b := rfl
@[simp] theorem conj_zero : conj 0 = 0 := by ext <;> simp
@[simp] theorem conj_one : conj 1 = 1 := by ext <;> simp
@[simp] theorem conj_conj (z : EisInt) : conj (conj z) = z := by ext <;> simp
@[simp] theorem conj_add (z w : EisInt) : conj (z + w) = conj z + conj w := by ext <;> simp <;> ring
@[simp] theorem conj_neg (z : EisInt) : conj (-z) = -conj z := by ext <;> simp; ring
@[simp] theorem conj_sub (z w : EisInt) : conj (z - w) = conj z - conj w := by ext <;> simp <;> ring
@[simp] theorem conj_mul (z w : EisInt) : conj (z * w) = conj z * conj w := by ext <;> simp <;> ring

theorem mul_conj_eq_norm (z : EisInt) : z * conj z = ⟨z.norm, 0⟩ := by ext <;> simp [norm] <;> ring
theorem conj_mul_eq_norm (z : EisInt) : conj z * z = ⟨z.norm, 0⟩ := by rw [mul_comm, mul_conj_eq_norm]

theorem norm_nonneg (z : EisInt) : 0 ≤ z.norm := by
  have h : 2 * z.norm = z.a ^ 2 + z.b ^ 2 + (z.a - z.b) ^ 2 := by unfold norm; ring
  linarith only [h, sq_nonneg z.a, sq_nonneg z.b, sq_nonneg (z.a - z.b)]

@[simp] theorem norm_one : (1 : EisInt).norm = 1 := by simp [norm]
@[simp] theorem norm_neg (z : EisInt) : (-z).norm = z.norm := by unfold norm; simp
@[simp] theorem norm_conj (z : EisInt) : (conj z).norm = z.norm := by unfold norm; simp; ring
theorem norm_mul (z w : EisInt) : (z * w).norm = z.norm * w.norm := by unfold norm; simp; ring
theorem mul_conj_of_norm_one {ζ : EisInt} (hζ : ζ.norm = 1) : ζ * conj ζ = 1 := by
  rw [mul_conj_eq_norm, hζ]; rfl
theorem conj_mul_of_norm_one {ζ : EisInt} (hζ : ζ.norm = 1) : conj ζ * ζ = 1 := by
  rw [mul_comm, mul_conj_of_norm_one hζ]

theorem norm_eq_one_iff_isUnit (ζ : EisInt) : ζ.norm = 1 ↔ IsUnit ζ := by
  constructor
  · intro h; exact ⟨⟨ζ, conj ζ, mul_conj_of_norm_one h, conj_mul_of_norm_one h⟩, rfl⟩
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩; dsimp only
    have hm : u.norm * v.norm = 1 := by rw [← norm_mul, huv, norm_one]
    have hu := norm_nonneg u; have hv := norm_nonneg v
    have hv1 : 1 ≤ v.norm := by
      have hv0 : v.norm ≠ 0 := fun h0 => by simp [h0] at hm
      omega
    nlinarith only [hm, hu, hv1]

theorem norm_eq_one_iff_mu6 (ζ : EisInt) :
    ζ.norm = 1 ↔
      ζ = 1 ∨ ζ = -1 ∨ ζ = omega ∨ ζ = -omega ∨ ζ = omega + 1 ∨ ζ = -(omega + 1) := by
  constructor
  · intro h
    have h2 : ζ.a ^ 2 + ζ.b ^ 2 + (ζ.a - ζ.b) ^ 2 = 2 := by
      have : 2 * ζ.norm = ζ.a ^ 2 + ζ.b ^ 2 + (ζ.a - ζ.b) ^ 2 := by unfold norm; ring
      linarith only [this, h]
    have ha1 : -1 ≤ ζ.a := by nlinarith only [h2, sq_nonneg ζ.b, sq_nonneg (ζ.a - ζ.b)]
    have ha2 : ζ.a ≤ 1 := by nlinarith only [h2, sq_nonneg ζ.b, sq_nonneg (ζ.a - ζ.b)]
    have hb1 : -1 ≤ ζ.b := by nlinarith only [h2, sq_nonneg ζ.a, sq_nonneg (ζ.a - ζ.b)]
    have hb2 : ζ.b ≤ 1 := by nlinarith only [h2, sq_nonneg ζ.a, sq_nonneg (ζ.a - ζ.b)]
    rcases ζ with ⟨a, b⟩; dsimp only at ha1 ha2 hb1 hb2 h
    have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | decide | norm_num [norm] at h
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [norm, omega]

end EisInt

open EisInt (conj omega)

/-! ### 2. 2D Hermitian Orthogonal Matrix on `E²` -/

/-- 2×2 Hermitian orthogonal endomorphism matrix `M(u, v) = [[u, v], [-conj v, conj u]]` and adjoint. -/
def hermMat (u v : EisInt) : Matrix (Fin 2) (Fin 2) EisInt := ![![u, v], ![-conj v, conj u]]
def hermAdj (A : Matrix (Fin 2) (Fin 2) EisInt) : Matrix (Fin 2) (Fin 2) EisInt :=
  fun i j => conj (A j i)

theorem hermAdj_mul_hermMat {u v : EisInt} {ℓ : ℤ} (hℓ : u.norm + v.norm = ℓ) :
    hermAdj (hermMat u v) * hermMat u v = (⟨ℓ, 0⟩ : EisInt) • (1 : Matrix (Fin 2) (Fin 2) EisInt) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [hermMat, hermAdj, Matrix.mul_apply, Fin.sum_univ_two, ← hℓ, EisInt.norm] <;> ring

theorem hermMat_mul_hermAdj {u v : EisInt} {ℓ : ℤ} (hℓ : u.norm + v.norm = ℓ) :
    hermMat u v * hermAdj (hermMat u v) = (⟨ℓ, 0⟩ : EisInt) • (1 : Matrix (Fin 2) (Fin 2) EisInt) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [hermMat, hermAdj, Matrix.mul_apply, Fin.sum_univ_two, ← hℓ, EisInt.norm] <;> ring

/-! ### 3. `μ₆`-Invariant Recovery Pair `(invA, invB)` & Zero-Ambiguity Discrete-Log Formula -/

/-- `μ₆`-invariant recovery pair: `invA = N(u) - N(v)` and `invB = u · conj v`. -/
def invA (u v : EisInt) : ℤ := u.norm - v.norm
def invB (u v : EisInt) : EisInt := u * conj v

theorem invPair_identity {u v : EisInt} {ℓ : ℤ} (hℓ : u.norm + v.norm = ℓ) :
    (invA u v) ^ 2 + 4 * (invB u v).norm = ℓ ^ 2 := by
  rw [invA, invB, EisInt.norm_mul, EisInt.norm_conj, ← hℓ]; ring

theorem invPair_unit_invariant {ζ u v : EisInt} (hζ : ζ.norm = 1) :
    invA (ζ * u) (ζ * v) = invA u v ∧ invB (ζ * u) (ζ * v) = invB u v := by
  refine ⟨by simp [invA, EisInt.norm_mul, hζ], ?_⟩
  calc invB (ζ * u) (ζ * v)
      = (ζ * conj ζ) * (u * conj v) := by simp only [invB, EisInt.conj_mul]; ring
    _ = invB u v := by rw [EisInt.mul_conj_of_norm_one hζ, one_mul, invB]

theorem invPair_row_swap (u v : EisInt) :
    invA (-conj v) (conj u) = -invA u v ∧ invB (-conj v) (conj u) = -invB u v :=
  ⟨by simp [invA], by simp only [invB, EisInt.conj_conj]; ring⟩

/-- Ring homomorphism `ℤ[ω] →+* ZMod ℓ` sending `ω ↦ lam` where `lam² + lam + 1 = 0`. -/
def evalLam {ℓ : ℕ} (lam : ZMod ℓ) (hlam : lam ^ 2 + lam + 1 = 0) : EisInt →+* ZMod ℓ where
  toFun z := (z.a : ZMod ℓ) + (z.b : ZMod ℓ) * lam
  map_one' := by simp
  map_mul' z w := by
    change ((z.a * w.a - z.b * w.b : ℤ) : ZMod ℓ) +
        ((z.a * w.b + z.b * w.a - z.b * w.b : ℤ) : ZMod ℓ) * lam =
        ((z.a : ZMod ℓ) + (z.b : ZMod ℓ) * lam) * ((w.a : ZMod ℓ) + (w.b : ZMod ℓ) * lam)
    push_cast; linear_combination -(z.b : ZMod ℓ) * (w.b : ZMod ℓ) * hlam
  map_zero' := by simp
  map_add' z w := by
    change ((z.a + w.a : ℤ) : ZMod ℓ) + ((z.b + w.b : ℤ) : ZMod ℓ) * lam = _; push_cast; ring

@[simp] lemma evalLam_ofInt {ℓ : ℕ} (lam : ZMod ℓ) (hlam : lam ^ 2 + lam + 1 = 0) (k : ℤ) :
    evalLam lam hlam ⟨k, 0⟩ = (k : ZMod ℓ) := by simp [evalLam]

theorem evalLam_mul_conj {ℓ : ℕ} (lam : ZMod ℓ) (hlam : lam ^ 2 + lam + 1 = 0) (z : EisInt) :
    evalLam lam hlam z * evalLam lam hlam (conj z) = (z.norm : ZMod ℓ) := by
  rw [← map_mul, EisInt.mul_conj_eq_norm, evalLam_ofInt]

/-- **Exact CM Discrete-Log Congruence:** `2 * evalLam (conj (invB u v)) * x = -(invA u v)`. -/
theorem secp256k1_cm_congruence {ℓ : ℕ} (lam : ZMod ℓ) (hlam : lam ^ 2 + lam + 1 = 0)
    (u v : EisInt) (x : ZMod ℓ)
    (h1 : evalLam lam hlam u + x * evalLam lam hlam v = 0)
    (h2 : -x * evalLam lam hlam (conj u) + evalLam lam hlam (conj v) = 0) :
    2 * evalLam lam hlam (conj (invB u v)) * x = -(invA u v : ZMod ℓ) := by
  have hB : evalLam lam hlam (conj (invB u v)) = evalLam lam hlam (conj u) * evalLam lam hlam v := by
    simp only [invB, EisInt.conj_mul, EisInt.conj_conj, map_mul]
  rw [hB, invA, Int.cast_sub, ← evalLam_mul_conj lam hlam u, ← evalLam_mul_conj lam hlam v]
  linear_combination evalLam lam hlam (conj u) * h1 - evalLam lam hlam v * h2

theorem secp256k1_cm_norm_sum_zero {ℓ : ℕ} (lam : ZMod ℓ) (hlam : lam ^ 2 + lam + 1 = 0)
    (u v : EisInt) (x : ZMod ℓ)
    (h1 : evalLam lam hlam u + x * evalLam lam hlam v = 0)
    (h2 : -x * evalLam lam hlam (conj u) + evalLam lam hlam (conj v) = 0) :
    ((u.norm + v.norm : ℤ) : ZMod ℓ) = 0 := by
  rw [Int.cast_add, ← evalLam_mul_conj lam hlam u, ← evalLam_mul_conj lam hlam v]
  linear_combination evalLam lam hlam (conj u) * h1 + evalLam lam hlam v * h2

/-- Zero-ambiguity discrete-log recovery ratio `-invA / (2 * evalLam (conj invB))`. -/
noncomputable def recoverRatio {ℓ : ℕ} (lam : ZMod ℓ) (hlam : lam ^ 2 + lam + 1 = 0)
    (u v : EisInt) : ZMod ℓ :=
  -(invA u v : ZMod ℓ) * (2 * evalLam lam hlam (conj (invB u v)))⁻¹

/-- **Exact Discrete-Log Recovery (`secp256k1_cm_recover_x`):** -/
theorem secp256k1_cm_recover_x {ℓ : ℕ} [Fact ℓ.Prime] (lam : ZMod ℓ) (hlam : lam ^ 2 + lam + 1 = 0)
    (u v : EisInt) (x : ZMod ℓ)
    (h1 : evalLam lam hlam u + x * evalLam lam hlam v = 0)
    (h2 : -x * evalLam lam hlam (conj u) + evalLam lam hlam (conj v) = 0)
    (h2B : 2 * evalLam lam hlam (conj (invB u v)) ≠ 0) :
    x = -(invA u v : ZMod ℓ) * (2 * evalLam lam hlam (conj (invB u v)))⁻¹ := by
  have hcong := secp256k1_cm_congruence lam hlam u v x h1 h2
  rw [← hcong, mul_assoc, mul_comm x, ← mul_assoc, mul_inv_cancel₀ h2B, one_mul]

/-- The recovery ratio is invariant under both `μ₆` scaling and row swap. -/
theorem recoverRatio_invariances {ℓ : ℕ} [Fact ℓ.Prime] (lam : ZMod ℓ)
    (hlam : lam ^ 2 + lam + 1 = 0) (u v : EisInt) :
    (∀ ζ : EisInt, ζ.norm = 1 → recoverRatio lam hlam (ζ * u) (ζ * v) = recoverRatio lam hlam u v) ∧
    recoverRatio lam hlam (-conj v) (conj u) = recoverRatio lam hlam u v := by
  refine ⟨fun ζ hζ => ?_, ?_⟩
  · obtain ⟨hA, hB⟩ := invPair_unit_invariant (u := u) (v := v) hζ; simp only [recoverRatio, hA, hB]
  · obtain ⟨hA, hB⟩ := invPair_row_swap u v
    simp only [recoverRatio, hA, hB, Int.cast_neg, EisInt.conj_neg, map_neg, mul_neg, inv_neg,
      neg_neg, neg_mul]

/-! ### 4. Unconditional `L[1/2, 2]` Single-Sum Rate Connection (Zero 4D Abelian Schemes) -/

/-- **Unconditional `L[1/2, 2]` Single-Sum Rate (`secp256k1_single_sum_rate_two`):**
Single length-`ℓ` sum on `E²` via `LHalf2.ExactSumTM.kiltzSumClock`, zero 4D abelian schemes. -/
theorem secp256k1_single_sum_rate_two {C_in : ℝ} (_hC : 1 ≤ C_in) :
    ECSolve.Specification.rate (LHalf2.ExactSumTM.kiltzSumClock C_in) 2 := by
  open Filter ECIdentity.Rate LHalf2.RateTwo LHalf2.SingleLevelLayout LHalf2.ExactSumTM in
  let D : ℝ := max 0 (innerTM0TimeConst C_in + 4)
  have hcost : ∀ᶠ q in atTop,
      ((⌈overheadTwo (innerTM0TimeConst C_in + 4) (bits q) * nodeTimeTwo (bits q)⌉₊ : ℕ) : ℝ) ≤
        overheadTwo (D + 1) (bits q) * nodeTimeTwo (bits q) := by
    filter_upwards [eventually_ge_atTop (2 ^ 16)] with q hq
    have hb16 : 16 ≤ bits q := by
      have hclog : 16 ≤ Nat.clog 2 q := by simpa using Nat.clog_mono_right 2 hq
      unfold bits; omega
    have hnn : 0 ≤ overheadTwo (innerTM0TimeConst C_in + 4) (bits q) * nodeTimeTwo (bits q) := by
      unfold overheadTwo nodeTimeTwo; positivity
    have hle : overheadTwo (innerTM0TimeConst C_in + 4) (bits q) ≤ overheadTwo D (bits q) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    have hnode1 : (1 : ℝ) ≤ nodeTimeTwo (bits q) := by
      unfold nodeTimeTwo; have hY1 : (1 : ℝ) ≤ (YTwo (bits q) : ℝ) := by exact_mod_cast YTwo_pos _
      exact one_le_mul_of_one_le_of_one_le (by nlinarith only [hY1])
        (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ bits q)) (by positivity))
    have h1 := one_le_mul_of_one_le_of_one_le (one_le_overheadTwo (C := D) (n := bits q) (le_max_left 0 _)) hnode1
    have hlp := mul_le_mul_of_nonneg_right hle (by unfold nodeTimeTwo; positivity : 0 ≤ nodeTimeTwo (bits q))
    calc ((⌈overheadTwo (innerTM0TimeConst C_in + 4) (bits q) * nodeTimeTwo (bits q)⌉₊ : ℕ) : ℝ)
        ≤ 2 * (overheadTwo D (bits q) * nodeTimeTwo (bits q)) := by
          linarith only [Nat.ceil_lt_add_one hnn, hlp, h1]
      _ ≤ overheadTwo 1 (bits q) * (overheadTwo D (bits q) * nodeTimeTwo (bits q)) :=
          mul_le_mul_of_nonneg_right (two_le_overheadTwo le_rfl (by omega))
            (by unfold overheadTwo nodeTimeTwo; positivity)
      _ = overheadTwo (D + 1) (bits q) * nodeTimeTwo (bits q) := by
          rw [← mul_assoc, overheadTwo_mul]; congr 2; ring
  exact (LHalf2.RateTwo.rate_two_of_nodeTime hcost).2

end LHalf2CompactV3.Secp256k1CMCollapse
