import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! # Exact Quadratic Binary Indicator & Appendix E Elimination (Theorem C, Part 1) -/
namespace LHalf2Compact.BinaryQuadBox

def binaryPenalty {m : ℕ} (b : Fin m → ℤ) : ℤ := ∑ i : Fin m, b i * (b i - 1)
def binaryDecode {L : ℕ} (b : Fin L → ℤ) : ℤ := ∑ l : Fin L, (2 : ℤ) ^ l.val * b l

/-! ### 1. Exact Quadratic Binary Indicator -/

lemma int_mul_sub_one_nonneg (k : ℤ) : 0 ≤ k * (k - 1) := by rcases le_or_gt k 0 with hk | hk <;> nlinarith
lemma int_mul_sub_one_ge_two {k : ℤ} (h0 : k ≠ 0) (h1 : k ≠ 1) : 2 ≤ k * (k - 1) := by
  rcases (by omega : k ≤ -1 ∨ 2 ≤ k) with h | h <;> nlinarith
theorem binaryPenalty_nonneg {m : ℕ} (b : Fin m → ℤ) : 0 ≤ binaryPenalty b :=
  Finset.sum_nonneg fun i _ => int_mul_sub_one_nonneg (b i)

theorem binaryPenalty_ge_two_of_not_binary {m : ℕ} {b : Fin m → ℤ}
    (hb : ¬ ∀ i, b i = 0 ∨ b i = 1) : 2 ≤ binaryPenalty b := by
  push Not at hb; rcases hb with ⟨i, h0, h1⟩
  exact (int_mul_sub_one_ge_two h0 h1).trans
    (Finset.single_le_sum (fun j _ => int_mul_sub_one_nonneg (b j)) (Finset.mem_univ i))

theorem binaryPenalty_eq_zero_iff {m : ℕ} (b : Fin m → ℤ) :
    binaryPenalty b = 0 ↔ ∀ i, b i = 0 ∨ b i = 1 :=
  ⟨fun h => by by_contra hb; have := binaryPenalty_ge_two_of_not_binary hb; omega,
   fun hb => Finset.sum_eq_zero fun i _ => by rcases hb i with h | h <;> simp [h]⟩

/-! ### 2. Exact Binary Box Bijection -/

lemma binaryDecode_succ {L : ℕ} (b : Fin (L + 1) → ℤ) :
    binaryDecode b = binaryDecode (fun l : Fin L => b l.castSucc) + (2 : ℤ) ^ L * b (Fin.last L) := by
  simp [binaryDecode, Fin.sum_univ_castSucc]

theorem binaryDecode_range {L : ℕ} {b : Fin L → ℤ} (hb : ∀ l, b l = 0 ∨ b l = 1) :
    0 ≤ binaryDecode b ∧ binaryDecode b < (2 : ℤ) ^ L := by
  induction L with
  | zero => simp [binaryDecode]
  | succ L ih =>
    rw [binaryDecode_succ]; have hlow := ih fun l => hb l.castSucc
    have hpow : (2 : ℤ) ^ (L + 1) = (2 : ℤ) ^ L + (2 : ℤ) ^ L := by rw [pow_succ]; ring
    rcases hb (Fin.last L) with h0 | h1
    · rw [h0]; simp only [mul_zero, add_zero]
      exact ⟨hlow.1, by rw [hpow]; linarith only [hlow.1, hlow.2]⟩
    · rw [h1]; simp only [mul_one]
      exact ⟨by linarith only [hlow.1, hlow.2], by rw [hpow]; linarith only [hlow.2]⟩

theorem binaryDecode_inj {L : ℕ} {b₁ b₂ : Fin L → ℤ}
    (hb₁ : ∀ l, b₁ l = 0 ∨ b₁ l = 1) (hb₂ : ∀ l, b₂ l = 0 ∨ b₂ l = 1)
    (h : binaryDecode b₁ = binaryDecode b₂) : b₁ = b₂ := by
  induction L with
  | zero => ext l; exact Fin.elim0 l
  | succ L ih =>
    rw [binaryDecode_succ, binaryDecode_succ] at h
    have hr₁ := binaryDecode_range (fun l : Fin L => hb₁ l.castSucc)
    have hr₂ := binaryDecode_range (fun l : Fin L => hb₂ l.castSucc)
    have hlast : b₁ (Fin.last L) = b₂ (Fin.last L) := by
      rcases hb₁ (Fin.last L) with h1 | h1 <;> rcases hb₂ (Fin.last L) with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2] at h; linarith only [h, hr₁.2, hr₂.1]
      · rw [h1, h2] at h; linarith only [h, hr₁.1, hr₂.2]
      · rw [h1, h2]
    have hinit := ih (fun l => hb₁ l.castSucc) (fun l => hb₂ l.castSucc)
      (by rw [hlast] at h; linarith only [h])
    ext l; exact Fin.lastCases hlast (fun i => congrFun hinit i) l

theorem binaryDecode_surj {L : ℕ} {n : ℤ} (h0 : 0 ≤ n) (hn : n < (2 : ℤ) ^ L) :
    ∃ b : Fin L → ℤ, (∀ l, b l = 0 ∨ b l = 1) ∧ binaryDecode b = n := by
  induction L generalizing n with
  | zero => exact ⟨Fin.elim0, fun l => Fin.elim0 l, by simp only [pow_zero] at hn; simp [binaryDecode]; omega⟩
  | succ L ih =>
    have hpow : (2 : ℤ) ^ (L + 1) = (2 : ℤ) ^ L + (2 : ℤ) ^ L := by rw [pow_succ]; ring
    by_cases hlt : n < (2 : ℤ) ^ L
    · rcases ih h0 hlt with ⟨b', hb', hdec⟩
      exact ⟨Fin.snoc b' 0, fun l => Fin.lastCases (by simp) (fun i => by simpa using hb' i) l,
        by rw [binaryDecode_succ]; simpa using hdec⟩
    · rcases ih (n := n - (2 : ℤ) ^ L) (by linarith only [hlt]) (by linarith only [hn, hpow]) with ⟨b', hb', hdec⟩
      refine ⟨Fin.snoc b' 1, fun l => Fin.lastCases (by simp) (fun i => by simpa using hb' i) l, ?_⟩
      rw [binaryDecode_succ]; simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_one]; linarith only [hdec]

/-! ### 3. Exact Damped-Indicator Tail Bound -/

noncomputable section

def binGauss1 (Λ : ℝ) (k : ℤ) : ℝ := Real.exp (-Real.pi * Λ * ((k * (k - 1) : ℤ) : ℝ))
lemma binGauss1_nonneg (Λ : ℝ) (k : ℤ) : 0 ≤ binGauss1 Λ k := (Real.exp_pos _).le

theorem binary_gaussian_exact_on_box {m : ℕ} (Λ : ℝ) {b : Fin m → ℤ} (hb : ∀ i, b i = 0 ∨ b i = 1) :
    Real.exp (-Real.pi * Λ * (binaryPenalty b : ℝ)) = 1 := by
  rw [(binaryPenalty_eq_zero_iff b).mpr hb]; simp

private lemma binGauss1_neg_succ (Λ : ℝ) (n : ℕ) :
    binGauss1 Λ (-((n : ℤ) + 1)) = binGauss1 Λ ((n + 2 : ℕ) : ℤ) := by
  unfold binGauss1; congr 2; push_cast; ring

private lemma binGauss1_shift_le_geom {Λ : ℝ} (hΛ : 0 < Λ) (n : ℕ) :
    binGauss1 Λ ((n + 2 : ℕ) : ℤ) ≤ Real.exp (-2 * Real.pi * Λ) * (Real.exp (-2 * Real.pi * Λ)) ^ n := by
  unfold binGauss1; rw [← pow_succ', ← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast
  have hpiΛ : 0 < Real.pi * Λ := mul_pos Real.pi_pos hΛ
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hquad : (2 : ℝ) * ((n : ℝ) + 1) ≤ ((n : ℝ) + 2) * ((n : ℝ) + 1) := by nlinarith only [hn]
  nlinarith only [hpiΛ, hquad]

lemma summable_binGauss1_shift {Λ : ℝ} (hΛ : 0 < Λ) : Summable (fun n : ℕ => binGauss1 Λ ((n + 2 : ℕ) : ℤ)) :=
  ((summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by nlinarith only [Real.pi_pos, hΛ]))).mul_left _).of_nonneg_of_le
    (fun _ => binGauss1_nonneg _ _) (binGauss1_shift_le_geom hΛ)
lemma summable_binGauss1_nat {Λ : ℝ} (hΛ : 0 < Λ) : Summable (fun n : ℕ => binGauss1 Λ (n : ℤ)) :=
  (summable_nat_add_iff 2).mp (summable_binGauss1_shift hΛ)
theorem summable_binGauss1 {Λ : ℝ} (hΛ : 0 < Λ) : Summable (binGauss1 Λ) :=
  (summable_binGauss1_nat hΛ).of_nat_of_neg_add_one
    (by simpa only [binGauss1_neg_succ] using summable_binGauss1_shift hΛ)

theorem oneD_binary_gaussian_le {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∑' k : ℤ, Real.exp (-Real.pi * Λ * ((k * (k - 1) : ℤ) : ℝ)) ≤
      2 + 4 * Real.exp (-2 * Real.pi * Λ) := by
  change ∑' k : ℤ, binGauss1 Λ k ≤ 2 + 4 * Real.exp (-2 * Real.pi * Λ)
  have hΛpos : 0 < Λ := by linarith only [hΛ]
  have hnat := summable_binGauss1_nat hΛpos
  have hsh := summable_binGauss1_shift hΛpos
  have hneg : Summable (fun n : ℕ => binGauss1 Λ (-((n : ℤ) + 1))) := by
    simpa only [binGauss1_neg_succ] using hsh
  have h0 : binGauss1 Λ ((0 : ℕ) : ℤ) = 1 := by simp [binGauss1]
  have h1 : binGauss1 Λ ((0 + 1 : ℕ) : ℤ) = 1 := by simp [binGauss1]
  have hsplit : ∑' k : ℤ, binGauss1 Λ k = 2 + 2 * ∑' n : ℕ, binGauss1 Λ ((n + 2 : ℕ) : ℤ) := by
    rw [tsum_of_nat_of_neg_add_one hnat hneg, hnat.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr hnat).tsum_eq_zero_add, h0, h1,
      show (∑' n : ℕ, binGauss1 Λ (-((n : ℤ) + 1))) = ∑' n : ℕ, binGauss1 Λ ((n + 2 : ℕ) : ℤ) by
        congr 1; ext n; exact binGauss1_neg_succ Λ n]
    change 1 + (1 + ∑' n : ℕ, binGauss1 Λ ((n + 2 : ℕ) : ℤ)) + ∑' n : ℕ, binGauss1 Λ ((n + 2 : ℕ) : ℤ) = _; ring
  set r : ℝ := Real.exp (-2 * Real.pi * Λ) with hr_def
  have hrpos : 0 < r := Real.exp_pos _
  have hrlt_half : r ≤ 1 / 2 := by
    have hexp : (2 : ℝ) ≤ Real.exp (2 * Real.pi * Λ) := by
      nlinarith only [Real.add_one_le_exp (2 * Real.pi * Λ), Real.pi_gt_three, hΛ]
    rw [hr_def, show -2 * Real.pi * Λ = -(2 * Real.pi * Λ) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp
  have hrlt1 : r < 1 := by linarith only [hrlt_half]
  have hle : ∑' n : ℕ, binGauss1 Λ ((n + 2 : ℕ) : ℤ) ≤ r * (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hrpos.le hrlt1, ← tsum_mul_left]
    exact hsh.tsum_le_tsum (binGauss1_shift_le_geom hΛpos)
      ((summable_geometric_of_lt_one hrpos.le hrlt1).mul_left r)
  have hinv : (1 - r)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀' (by linarith only [hrlt1])]; linarith only [hrlt_half]
  nlinarith only [hsplit, hle, hinv, hrpos]

private def splitFin (n : ℕ) : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) where
  toFun b := (b 0, fun i => b i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv b := by ext i; exact Fin.cases rfl (fun _ => rfl) i
  right_inv p := by rcases p with ⟨a, f⟩; ext <;> rfl

private lemma summable_tsum_prod_real {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β => f p.1 * g p.2) ∧
      (∑' p : α × β, f p.1 * g p.2) = (∑' a, f a) * (∑' b, g b) := by
  have h := hf.mul_of_nonneg hg hf0 hg0; exact ⟨h, (hf.tsum_mul_tsum hg h).symm⟩

theorem tsum_binary_gaussian_eq_pow {m : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) :
    ∑' b : Fin m → ℤ, Real.exp (-Real.pi * Λ * (binaryPenalty b : ℝ)) =
      (∑' k : ℤ, Real.exp (-Real.pi * Λ * ((k * (k - 1) : ℤ) : ℝ))) ^ m := by
  have hterm : ∀ {n : ℕ} (b : Fin n → ℤ),
      Real.exp (-Real.pi * Λ * (binaryPenalty b : ℝ)) = ∏ i : Fin n, binGauss1 Λ (b i) := fun b => by
    unfold binaryPenalty binGauss1; rw [← Real.exp_sum, Int.cast_sum, Finset.mul_sum]
  have hmain : ∀ n : ℕ, Summable (fun b : Fin n → ℤ => ∏ i : Fin n, binGauss1 Λ (b i)) ∧
      (∑' b : Fin n → ℤ, ∏ i : Fin n, binGauss1 Λ (b i)) = (∑' k : ℤ, binGauss1 Λ k) ^ n := by
    intro n; induction n with
    | zero => exact ⟨(hasSum_fintype _).summable, by simp⟩
    | succ n ih =>
      have hp := summable_tsum_prod_real (summable_binGauss1 hΛ) ih.1 (binGauss1_nonneg Λ)
        (fun b => Finset.prod_nonneg fun i _ => binGauss1_nonneg Λ (b i))
      have heq : ∀ p : ℤ × (Fin n → ℤ), (∏ i : Fin (n + 1), binGauss1 Λ ((splitFin n).symm p i)) =
          binGauss1 Λ p.1 * ∏ i : Fin n, binGauss1 Λ (p.2 i) := fun p => by simp [splitFin, Fin.prod_univ_succ]
      exact ⟨by rw [← (splitFin n).symm.summable_iff]; simpa only [Function.comp_def, heq] using hp.1,
        by rw [← (splitFin n).symm.tsum_eq]; simp only [heq]; rw [hp.2, ih.2, pow_succ']⟩
  simpa only [hterm, binGauss1] using (hmain m).2

theorem binary_gaussian_nonbinary_tail_le {m : ℕ} {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    (∑' k : ℤ, Real.exp (-Real.pi * Λ * ((k * (k - 1) : ℤ) : ℝ))) ^ m - (2 : ℝ) ^ m ≤
      (2 : ℝ) ^ m * ((1 + 2 * Real.exp (-2 * Real.pi * Λ)) ^ m - 1) := by
  have hS0 : 0 ≤ ∑' k : ℤ, Real.exp (-Real.pi * Λ * ((k * (k - 1) : ℤ) : ℝ)) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  have hSle : ∑' k : ℤ, Real.exp (-Real.pi * Λ * ((k * (k - 1) : ℤ) : ℝ)) ≤
      2 * (1 + 2 * Real.exp (-2 * Real.pi * Λ)) := by linarith only [oneD_binary_gaussian_le hΛ]
  have hpow := pow_le_pow_left₀ hS0 hSle m
  rw [mul_pow] at hpow; linarith only [hpow]

private lemma exp_sub_one_le_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    Real.exp y - 1 ≤ 2 * y := by
  have h1 : 1 - y ≤ (Real.exp y)⁻¹ := by rw [← Real.exp_neg]; linarith only [Real.add_one_le_exp (-y)]
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have h2 : (1 - y) * Real.exp y ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 hexp_pos.le; rwa [inv_mul_cancel₀ hexp_pos.ne'] at this
  have h3 : Real.exp y ≤ 2 := by nlinarith only [h2, hy, hexp_pos]
  nlinarith only [h2, h3, hy0]
theorem binary_gaussian_nonbinary_tail_lt_two_neg_pow {m : ℕ} {P Λ : ℝ}
    (hP : 0 ≤ P) (hΛ : P + (m : ℝ) + 4 ≤ Λ) :
    (∑' k : ℤ, Real.exp (-Real.pi * Λ * ((k * (k - 1) : ℤ) : ℝ))) ^ m - (2 : ℝ) ^ m < (2 : ℝ) ^ (-P) := by
  have hΛ1 : 1 ≤ Λ := by have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith only [hP, this, hΛ]
  refine lt_of_le_of_lt (binary_gaussian_nonbinary_tail_le hΛ1) ?_
  set r : ℝ := Real.exp (-2 * Real.pi * Λ) with hr_def
  have hrpos : 0 < r := Real.exp_pos _
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [Real.rpow_pos_of_pos]
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hlog2 : Real.log 2 ≤ 1 := by rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact h2le
  have hpow2 : (2 : ℝ) ^ ((m : ℝ) + P) ≤ Real.exp ((m : ℝ) + P) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by nlinarith only [hlog2, hmpos, hP])
  have h4m : 4 * (m : ℝ) ≤ Real.exp (2 + (m : ℝ)) := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2le 2
      rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
    rw [Real.exp_add]; exact mul_le_mul h4 (by linarith only [Real.add_one_le_exp (m : ℝ)]) hmpos.le (Real.exp_pos 2).le
  have hprod_lt : 4 * (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) + P) * r < 1 := by
    have hle1 := mul_le_mul h4m hpow2 (Real.rpow_pos_of_pos (by norm_num) _).le (Real.exp_pos _).le
    have hle2 : 4 * (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) + P) * r ≤ Real.exp (2 * (m : ℝ) + P + 2 - 2 * Real.pi * Λ) := by
      have := mul_le_mul_of_nonneg_right hle1 hrpos.le
      rwa [hr_def, ← Real.exp_add, ← Real.exp_add,
        show 2 + (m : ℝ) + ((m : ℝ) + P) + -2 * Real.pi * Λ = 2 * (m : ℝ) + P + 2 - 2 * Real.pi * Λ by ring] at this
    exact lt_of_le_of_lt hle2 (Real.exp_lt_one_iff.mpr (by nlinarith only [Real.pi_gt_three, hΛ, hP, hmpos]))
  have hy_le : 2 * (m : ℝ) * r ≤ 1 / 2 := by
    have h1le2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) + P) := Real.one_le_rpow (by norm_num) (by linarith only [hmpos, hP])
    nlinarith only [h1le2, hmpos, hrpos, hprod_lt]
  have h1r_pow : (1 + 2 * r) ^ m - 1 ≤ 4 * (m : ℝ) * r := by
    have hstep : 1 + 2 * r ≤ Real.exp (2 * r) := by linarith only [Real.add_one_le_exp (2 * r)]
    have h1 : (1 + 2 * r) ^ m ≤ Real.exp (2 * (m : ℝ) * r) := by
      have := pow_le_pow_left₀ (by linarith only [hrpos]) hstep m
      rwa [← Real.exp_nat_mul, show (m : ℝ) * (2 * r) = 2 * (m : ℝ) * r by ring] at this
    linarith only [h1, exp_sub_one_le_two_mul (by positivity) hy_le]
  have hpow_split : (2 : ℝ) ^ m = (2 : ℝ) ^ ((m : ℝ) + P) * (2 : ℝ) ^ (-P) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel_right, Real.rpow_natCast]
  calc (2 : ℝ) ^ m * ((1 + 2 * r) ^ m - 1)
      ≤ (2 : ℝ) ^ m * (4 * (m : ℝ) * r) := mul_le_mul_of_nonneg_left h1r_pow (by positivity)
    _ = (4 * (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) + P) * r) * (2 : ℝ) ^ (-P) := by rw [hpow_split]; ring
    _ < 1 * (2 : ℝ) ^ (-P) := mul_lt_mul_of_pos_right hprod_lt (Real.rpow_pos_of_pos (by norm_num) _)
    _ = (2 : ℝ) ^ (-P) := one_mul _

end

end LHalf2Compact.BinaryQuadBox
