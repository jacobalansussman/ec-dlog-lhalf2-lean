import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Complex.Basic

/-!
# Exact FWHT XOR-Convolution Diagonalization of Appendix F Doubling

Formalizes the Walsh–Hadamard Transform (WHT) on `Fin r → Bool` and proves:
1. Character homomorphism & orthogonality (`bSign_bxor`, `bSign_comm`, `wht_orthogonality`).
2. WHT inversion (`wht_inv`) and XOR-convolution diagonalization (`wht_xorConv`).
3. Exact diagonalization of Kiltz Appendix F Eq. (F.2) (`kiltz_doubling_eq_xorConv`,
   `kiltz_doubling_wht_diagonal`) after exponential distance rescaling.
4. Recursive butterfly FWHT (`fwht`, `fwht_eq_wht`) and exact cost `fwhtOps r = r * 2 ^ r ≤ 4 ^ r`.
-/

namespace LHalf2Compact.FWHTDoubling

open scoped BigOperators
noncomputable section

/-- Bitwise XOR on `r`-bit Boolean vectors. -/
def bxor {r : ℕ} (a b : Fin r → Bool) : Fin r → Bool := fun i => xor (a i) (b i)

/-- Walsh–Hadamard character `(-1)^(a · χ)` on `Fin r → Bool`. -/
def bSign {r : ℕ} (a χ : Fin r → Bool) : ℂ :=
  ∏ i : Fin r, if a i && χ i then (-1 : ℂ) else 1

/-- Walsh–Hadamard Transform on `Fin r → Bool`. -/
def wht {r : ℕ} (f : (Fin r → Bool) → ℂ) (χ : Fin r → Bool) : ℂ :=
  ∑ a : Fin r → Bool, bSign a χ * f a

/-- XOR convolution on `Fin r → Bool`. -/
def xorConv {r : ℕ} (f g : (Fin r → Bool) → ℂ) (a : Fin r → Bool) : ℂ :=
  ∑ b : Fin r → Bool, f (bxor a b) * g b

/-- Exponentially rescaled array `a ↦ exp(α · d(a)) · A(a)`. -/
def scaleExp {r : ℕ} (α : ℝ) (d : (Fin r → Bool) → ℝ)
    (A : (Fin r → Bool) → ℂ) (a : Fin r → Bool) : ℂ :=
  (Real.exp (α * d a) : ℂ) * A a

lemma bxor_comm {r : ℕ} (a b : Fin r → Bool) : bxor a b = bxor b a := by
  funext i; simp [bxor, Bool.xor_comm]

lemma bxor_cancel_right {r : ℕ} (a b : Fin r → Bool) : bxor (bxor a b) b = a := by
  funext i; simp only [bxor]; cases a i <;> cases b i <;> rfl

/-- Translation by `b` under bitwise XOR is an involution equivalence. -/
def bxorEquiv {r : ℕ} (b : Fin r → Bool) : (Fin r → Bool) ≃ (Fin r → Bool) where
  toFun a := bxor a b
  invFun a := bxor a b
  left_inv a := bxor_cancel_right a b
  right_inv a := bxor_cancel_right a b

private lemma bool_sign_xor (x y z : Bool) :
    (if xor x y && z then (-1 : ℂ) else 1) =
      (if x && z then (-1 : ℂ) else 1) * (if y && z then (-1 : ℂ) else 1) := by
  cases x <;> cases y <;> cases z <;> simp

private lemma bool_sign_comm (x z : Bool) :
    (if x && z then (-1 : ℂ) else 1) = (if z && x then (-1 : ℂ) else 1) := by
  cases x <;> cases z <;> rfl

/-- Character homomorphism with respect to bitwise XOR. -/
theorem bSign_bxor {r : ℕ} (a b χ : Fin r → Bool) :
    bSign (bxor a b) χ = bSign a χ * bSign b χ := by
  simp only [bSign, bxor, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => bool_sign_xor (a i) (b i) (χ i)

/-- Symmetry of the Walsh–Hadamard character. -/
theorem bSign_comm {r : ℕ} (a χ : Fin r → Bool) : bSign a χ = bSign χ a := by
  simp only [bSign]
  exact Finset.prod_congr rfl fun i _ => bool_sign_comm (a i) (χ i)

/-- Orthogonality of Walsh–Hadamard characters on `Fin r → Bool`. -/
theorem wht_orthogonality {r : ℕ} (a b : Fin r → Bool) :
    ∑ χ : Fin r → Bool, bSign a χ * bSign b χ = if a = b then (2 : ℂ) ^ r else 0 := by
  simp_rw [← bSign_bxor a b, bSign]
  rw [← Fintype.prod_sum (fun i (x : Bool) => if bxor a b i && x then (-1 : ℂ) else 1)]
  have hfac : ∀ i : Fin r,
      (∑ x : Bool, if bxor a b i && x then (-1 : ℂ) else 1) =
        if bxor a b i then 0 else 2 := fun i => by
    cases hbi : bxor a b i <;> [simp [one_add_one_eq_two]; simp]
  simp_rw [hfac]
  split_ifs with hab
  · subst hab
    have hzero : ∀ i : Fin r, bxor a a i = false := fun i => by
      simp only [bxor]; cases a i <;> rfl
    simp [hzero]
  · have hne : ∃ i : Fin r, a i ≠ b i := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    rcases hne with ⟨i, hi⟩
    have htrue : bxor a b i = true := by
      simp only [bxor]; cases ha : a i <;> cases hb : b i <;> simp_all
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [htrue])

/-- Walsh–Hadamard inversion formula: `WHT(WHT(f)) = 2^r · f`. -/
theorem wht_inv {r : ℕ} (f : (Fin r → Bool) → ℂ) (a : Fin r → Bool) :
    wht (wht f) a = (2 : ℂ) ^ r * f a := by
  simp only [wht, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrew : ∀ b : Fin r → Bool,
      (∑ χ : Fin r → Bool, bSign χ a * (bSign b χ * f b)) =
        (∑ χ : Fin r → Bool, bSign a χ * bSign b χ) * f b := fun b => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ _ => by rw [bSign_comm χ a, mul_assoc]
  simp_rw [hrew, wht_orthogonality]
  simp [Finset.sum_ite_eq]

/-- Walsh–Hadamard Transform diagonalizes XOR convolution into pointwise multiplication. -/
theorem wht_xorConv {r : ℕ} (f g : (Fin r → Bool) → ℂ) (χ : Fin r → Bool) :
    wht (xorConv f g) χ = wht f χ * wht g χ := by
  unfold wht xorConv; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ b : Fin r → Bool,
      (∑ a : Fin r → Bool, bSign a χ * (f (bxor a b) * g b)) =
        (∑ c : Fin r → Bool, bSign c χ * f c) * (bSign b χ * g b) := fun b => by
    have hsub := Fintype.sum_equiv (bxorEquiv b)
      (fun c => bSign (bxor c b) χ * (f (bxor (bxor c b) b) * g b))
      (fun a => bSign a χ * (f (bxor a b) * g b)) (fun _ => rfl)
    rw [← hsub, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by dsimp only; rw [bxor_cancel_right, bSign_bxor]; ring
  simp_rw [hinner]

private lemma exp_rescale_sum {r : ℕ} (d_h d_0 : (Fin r → Bool) → ℝ) (τ : ℝ)
    (P Q : (Fin r → Bool) → ℂ) (a : Fin r → Bool) :
    (Real.exp (-2 * Real.pi * τ * d_h a) : ℂ) *
      (∑ b : Fin r → Bool,
        (Real.exp (-2 * Real.pi * τ * (d_h (bxor a b) + d_0 b - d_h a)) : ℂ) *
          P (bxor a b) * Q b) =
    xorConv (scaleExp (-2 * Real.pi * τ) d_h P) (scaleExp (-2 * Real.pi * τ) d_0 Q) a := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hexpC :
      (Real.exp (-2 * Real.pi * τ * d_h a) : ℂ) *
        (Real.exp (-2 * Real.pi * τ * (d_h (bxor a b) + d_0 b - d_h a)) : ℂ) =
      (Real.exp (-2 * Real.pi * τ * d_h (bxor a b)) : ℂ) *
        (Real.exp (-2 * Real.pi * τ * d_0 b) : ℂ) := by
    exact_mod_cast (show Real.exp (-2 * Real.pi * τ * d_h a) *
        Real.exp (-2 * Real.pi * τ * (d_h (bxor a b) + d_0 b - d_h a)) =
      Real.exp (-2 * Real.pi * τ * d_h (bxor a b)) * Real.exp (-2 * Real.pi * τ * d_0 b) by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
  simp only [scaleExp]
  calc _ = ((Real.exp (-2 * Real.pi * τ * d_h a) : ℂ) *
          (Real.exp (-2 * Real.pi * τ * (d_h (bxor a b) + d_0 b - d_h a)) : ℂ)) *
          (P (bxor a b) * Q b) := by ring
    _ = ((Real.exp (-2 * Real.pi * τ * d_h (bxor a b)) : ℂ) *
          (Real.exp (-2 * Real.pi * τ * d_0 b) : ℂ)) * (P (bxor a b) * Q b) := by rw [hexpC]
    _ = _ := by ring

private lemma sq_exp_half (τ d : ℝ) :
    (Real.exp (-Real.pi * τ * d) : ℂ) * (Real.exp (-Real.pi * τ * d) : ℂ) =
      (Real.exp (-2 * Real.pi * τ * d) : ℂ) := by
  exact_mod_cast (show Real.exp (-Real.pi * τ * d) * Real.exp (-Real.pi * τ * d) =
    Real.exp (-2 * Real.pi * τ * d) by rw [← Real.exp_add]; congr 1; ring)

/-- **Appendix F Eq. (F.2) as Exact XOR Convolutions:**
Rescaling by `exp(-π τ d_h)` (at `τ`) and `exp(-2 π τ d_*)` (at `2τ`) converts Kiltz's
Appendix F doubling recurrences into pure XOR convolutions. -/
theorem kiltz_doubling_eq_xorConv {r : ℕ}
    (d_h d_0 : (Fin r → Bool) → ℝ) (τ : ℝ)
    (M_tau M_2tau_h M_2tau_0 Z_tau Z_2tau_h Z_2tau_0 : (Fin r → Bool) → ℂ)
    (hM : ∀ a, M_tau a ^ 2 = ∑ b : Fin r → Bool,
      (Real.exp (-2 * Real.pi * τ * (d_h (bxor a b) + d_0 b - d_h a)) : ℂ) *
        M_2tau_h (bxor a b) * M_2tau_0 b)
    (hZ : ∀ a, M_tau a * Z_tau a = ∑ b : Fin r → Bool,
      (Real.exp (-2 * Real.pi * τ * (d_h (bxor a b) + d_0 b - d_h a)) : ℂ) *
        Z_2tau_h (bxor a b) * Z_2tau_0 b) :
    let Mtilde_tau := scaleExp (-Real.pi * τ) d_h M_tau
    let Ztilde_tau := scaleExp (-Real.pi * τ) d_h Z_tau
    let Mtilde_2tau_h := scaleExp (-2 * Real.pi * τ) d_h M_2tau_h
    let Mtilde_2tau_0 := scaleExp (-2 * Real.pi * τ) d_0 M_2tau_0
    let Ztilde_2tau_h := scaleExp (-2 * Real.pi * τ) d_h Z_2tau_h
    let Ztilde_2tau_0 := scaleExp (-2 * Real.pi * τ) d_0 Z_2tau_0
    (fun a => Mtilde_tau a ^ 2) = xorConv Mtilde_2tau_h Mtilde_2tau_0 ∧
    (fun a => Mtilde_tau a * Ztilde_tau a) = xorConv Ztilde_2tau_h Ztilde_2tau_0 := by
  refine ⟨funext fun a => ?_, funext fun a => ?_⟩
  · simp only [scaleExp]
    rw [show ((Real.exp (-Real.pi * τ * d_h a) : ℂ) * M_tau a) ^ 2 =
        ((Real.exp (-Real.pi * τ * d_h a) : ℂ) * (Real.exp (-Real.pi * τ * d_h a) : ℂ)) *
          M_tau a ^ 2 by ring, sq_exp_half, hM a]
    exact exp_rescale_sum d_h d_0 τ M_2tau_h M_2tau_0 a
  · simp only [scaleExp]
    rw [show ((Real.exp (-Real.pi * τ * d_h a) : ℂ) * M_tau a) *
        ((Real.exp (-Real.pi * τ * d_h a) : ℂ) * Z_tau a) =
        ((Real.exp (-Real.pi * τ * d_h a) : ℂ) * (Real.exp (-Real.pi * τ * d_h a) : ℂ)) *
          (M_tau a * Z_tau a) by ring, sq_exp_half, hZ a]
    exact exp_rescale_sum d_h d_0 τ Z_2tau_h Z_2tau_0 a

/-- **Theorem C Part 2 (`kiltz_doubling_wht_diagonal`):**
Under the WHT, Kiltz Appendix F Eq. (F.2) diagonalizes into pointwise products. -/
theorem kiltz_doubling_wht_diagonal {r : ℕ}
    (d_h d_0 : (Fin r → Bool) → ℝ) (τ : ℝ)
    (M_tau M_2tau_h M_2tau_0 Z_tau Z_2tau_h Z_2tau_0 : (Fin r → Bool) → ℂ)
    (hM : ∀ a, M_tau a ^ 2 = ∑ b : Fin r → Bool,
      (Real.exp (-2 * Real.pi * τ * (d_h (bxor a b) + d_0 b - d_h a)) : ℂ) *
        M_2tau_h (bxor a b) * M_2tau_0 b)
    (hZ : ∀ a, M_tau a * Z_tau a = ∑ b : Fin r → Bool,
      (Real.exp (-2 * Real.pi * τ * (d_h (bxor a b) + d_0 b - d_h a)) : ℂ) *
        Z_2tau_h (bxor a b) * Z_2tau_0 b)
    (χ : Fin r → Bool) :
    let Mtilde_tau := scaleExp (-Real.pi * τ) d_h M_tau
    let Ztilde_tau := scaleExp (-Real.pi * τ) d_h Z_tau
    let Mtilde_2tau_h := scaleExp (-2 * Real.pi * τ) d_h M_2tau_h
    let Mtilde_2tau_0 := scaleExp (-2 * Real.pi * τ) d_0 M_2tau_0
    let Ztilde_2tau_h := scaleExp (-2 * Real.pi * τ) d_h Z_2tau_h
    let Ztilde_2tau_0 := scaleExp (-2 * Real.pi * τ) d_0 Z_2tau_0
    wht (fun a => Mtilde_tau a ^ 2) χ = wht Mtilde_2tau_h χ * wht Mtilde_2tau_0 χ ∧
    wht (fun a => Mtilde_tau a * Ztilde_tau a) χ = wht Ztilde_2tau_h χ * wht Ztilde_2tau_0 χ := by
  obtain ⟨hMc, hZc⟩ := kiltz_doubling_eq_xorConv d_h d_0 τ
    M_tau M_2tau_h M_2tau_0 Z_tau Z_2tau_h Z_2tau_0 hM hZ
  exact ⟨by rw [hMc, wht_xorConv], by rw [hZc, wht_xorConv]⟩

/-- Recursive divide-and-conquer butterfly Fast Walsh–Hadamard Transform. -/
def fwht : ∀ {r : ℕ}, ((Fin r → Bool) → ℂ) → (Fin r → Bool) → ℂ
  | 0, f, _ => f Fin.elim0
  | _ + 1, f, χ =>
    let w0 := fwht (fun a => f (Fin.cons false a)) (Fin.tail χ)
    let w1 := fwht (fun a => f (Fin.cons true a)) (Fin.tail χ)
    if χ 0 then w0 - w1 else w0 + w1

/-- Exact equivalence between the butterfly algorithm `fwht` and the direct sum `wht`. -/
theorem fwht_eq_wht : ∀ {r : ℕ} (f : (Fin r → Bool) → ℂ), fwht f = wht f
  | 0, f => by
    funext χ; simp only [fwht, wht]; rw [Fintype.sum_unique]
    simp only [bSign, Finset.univ_eq_empty, Finset.prod_empty, one_mul]; congr 1
  | r + 1, f => by
    funext χ; simp only [fwht, fwht_eq_wht, wht]
    have hsplit : (∑ a : Fin (r + 1) → Bool, bSign a χ * f a) =
        ∑ p : Bool × (Fin r → Bool), bSign (Fin.cons p.1 p.2) χ * f (Fin.cons p.1 p.2) :=
      (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (r + 1) => Bool) _ _ fun _ => rfl).symm
    rw [hsplit, Fintype.sum_prod_type]
    have hsign : ∀ (b : Bool) (a : Fin r → Bool),
        bSign (Fin.cons b a) χ =
          (if b && χ 0 then (-1 : ℂ) else 1) * bSign a (Fin.tail χ) := fun b a => by
      simp only [bSign, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]; rfl
    simp_rw [hsign, Fintype.sum_bool]
    cases h0 : χ 0 <;> simp [Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]

/-- Exact scalar addition/subtraction count of the recursive butterfly FWHT on `2^r` entries. -/
def fwhtOps : ℕ → ℕ
  | 0 => 0
  | r + 1 => 2 * fwhtOps r + 2 ^ (r + 1)

/-- Alias for the butterfly operation count. -/
abbrev fwhtSteps : ℕ → ℕ := fwhtOps

/-- Exact closed form `fwhtOps r = r * 2 ^ r`. -/
theorem fwhtOps_eq (r : ℕ) : fwhtOps r = r * 2 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [fwhtOps, ih, pow_succ]; ring

/-- Butterfly FWHT strictly beats the naive `O(4^r)` Appendix F doubling sum for every `r`. -/
theorem fwhtOps_le (r : ℕ) : fwhtOps r ≤ 4 ^ r := by
  rw [fwhtOps_eq, show (4 : ℕ) ^ r = 2 ^ r * 2 ^ r by rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow]]
  exact Nat.mul_le_mul_right (2 ^ r) (Nat.le_of_lt Nat.lt_two_pow_self)

end
end LHalf2Compact.FWHTDoubling
