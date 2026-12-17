import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Radix-`Y` Digits and Exact Disjoint Box Partition of `[0, ℓ)`

Helper module for `LHalf2.BoxPartition` formalizing the radix-`Y` box partition
from Section 2.1 of Kiltz (2026) (`boxPartition_sum_eq`).
-/

namespace LHalf2.BoxPartition

def digit (Y i n : ℕ) : ℕ := (n / Y ^ i) % Y
def radixDigits (Y d j : ℕ) : Fin d → ℕ := fun i => digit Y i.val j
def evalRadix (Y : ℕ) {d : ℕ} (y : Fin d → ℕ) : ℕ := ∑ i : Fin d, Y ^ i.val * y i

def boxBound (Y d ℓ : ℕ) (pos : Fin d) : ℕ :=
  if pos.val + 1 = d then ℓ / Y ^ pos.val else digit Y pos.val ℓ

def boxInterval (Y d ℓ : ℕ) (pos i : Fin d) : Finset ℕ :=
  if pos < i then {digit Y i.val ℓ}
  else if i = pos then Finset.range (boxBound Y d ℓ pos)
  else Finset.range Y

def boxSet (Y d ℓ : ℕ) (pos : Fin d) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (boxInterval Y d ℓ pos)

theorem boxBound_eq_digit {Y d ℓ : ℕ} (hℓ : ℓ < Y ^ d) (pos : Fin d) :
    boxBound Y d ℓ pos = digit Y pos.val ℓ := by
  unfold boxBound digit
  split_ifs with h
  · have hpow : Y ^ d = Y ^ pos.val * Y := by rw [← pow_succ, h]
    rcases Nat.eq_zero_or_pos Y with rfl | hY
    · simp [hpow] at hℓ
    · exact (Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← hpow]))).symm
  · rfl

theorem boxInterval_subset_range {Y d ℓ : ℕ} (hY : 0 < Y) (hℓ : ℓ ≤ Y ^ d) (pos i : Fin d) :
    boxInterval Y d ℓ pos i ⊆ Finset.range Y := by
  intro x hx
  simp only [boxInterval] at hx
  split_ifs at hx with h1 h2
  · simp only [Finset.mem_singleton] at hx
    exact Finset.mem_range.mpr (hx ▸ Nat.mod_lt _ hY)
  · rw [Finset.mem_range] at hx ⊢
    have hle : boxBound Y d ℓ pos ≤ Y := by
      unfold boxBound
      split_ifs with h
      · have hpow : Y ^ d = Y ^ pos.val * Y := by rw [← pow_succ, h]
        exact Nat.div_le_of_le_mul (by rwa [← hpow])
      · exact (Nat.mod_lt _ hY).le
    exact hx.trans_le hle
  · exact hx

theorem mem_boxSet_lt {Y d ℓ : ℕ} (hY : 0 < Y) (hℓ : ℓ ≤ Y ^ d) {pos : Fin d} {y : Fin d → ℕ}
    (hy : y ∈ boxSet Y d ℓ pos) (i : Fin d) : y i < Y :=
  Finset.mem_range.mp (boxInterval_subset_range hY hℓ pos i ((Fintype.mem_piFinset.mp hy) i))

theorem boxInterval_card_le {Y d ℓ : ℕ} (hY : 0 < Y) (hℓ : ℓ ≤ Y ^ d) (pos i : Fin d) :
    (boxInterval Y d ℓ pos i).card ≤ Y :=
  (Finset.card_le_card (boxInterval_subset_range hY hℓ pos i)).trans_eq (Finset.card_range Y)

theorem evalRadix_lt {Y d : ℕ} (y : Fin d → ℕ) (hy : ∀ i, y i < Y) :
    evalRadix Y y < Y ^ d := by
  induction d with
  | zero => simp [evalRadix]
  | succ d ih =>
    rw [evalRadix, Fin.sum_univ_castSucc]
    have hlt := ih (fun i => y i.castSucc) (fun i => hy i.castSucc)
    have hlast : y (Fin.last d) + 1 ≤ Y := hy (Fin.last d)
    calc (∑ i : Fin d, Y ^ i.val * y i.castSucc) + Y ^ d * y (Fin.last d)
        < Y ^ d + Y ^ d * y (Fin.last d) := Nat.add_lt_add_right hlt _
      _ = Y ^ d * (y (Fin.last d) + 1) := by ring
      _ ≤ Y ^ d * Y := Nat.mul_le_mul_left _ hlast
      _ = Y ^ (d + 1) := by rw [pow_succ]

theorem evalRadix_radixDigits {Y d j : ℕ} (hj : j < Y ^ d) :
    evalRadix Y (radixDigits Y d j) = j := by
  induction d generalizing j with
  | zero =>
    simp only [pow_zero] at hj
    simp [evalRadix]
    omega
  | succ d ih =>
    rw [evalRadix, Fin.sum_univ_succ]
    have hdiv : j / Y < Y ^ d := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    have htail : (∑ i : Fin d, Y ^ i.succ.val * radixDigits Y (d + 1) j i.succ) =
        Y * evalRadix Y (radixDigits Y d (j / Y)) := by
      rw [evalRadix, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [radixDigits, digit, Fin.val_succ, pow_succ', mul_assoc, Nat.div_div_eq_div_mul]
    rw [htail, ih hdiv]
    simp only [radixDigits, digit, Fin.val_zero, pow_zero, Nat.div_one, one_mul]
    exact Nat.mod_add_div j Y

theorem radixDigits_evalRadix {Y d : ℕ} (hY : 0 < Y) (y : Fin d → ℕ) (hy : ∀ i, y i < Y) :
    radixDigits Y d (evalRadix Y y) = y := by
  induction d with
  | zero => funext i; exact Fin.elim0 i
  | succ d ih =>
    have hsplit : evalRadix Y y = y 0 + Y * evalRadix Y (fun i : Fin d => y i.succ) := by
      rw [evalRadix, Fin.sum_univ_succ, evalRadix, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc]
    have hmod : evalRadix Y y % Y = y 0 := by
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hy 0)]
    have hdiv : evalRadix Y y / Y = evalRadix Y (fun i : Fin d => y i.succ) := by
      rw [hsplit, Nat.add_mul_div_left _ _ hY, Nat.div_eq_of_lt (hy 0), zero_add]
    funext i
    refine Fin.cases (by simp [radixDigits, digit, hmod]) (fun k => ?_) i
    have hstep := congrFun (ih (fun j => y j.succ) (fun j => hy j.succ)) k
    simp only [radixDigits, digit, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
    exact hstep

private lemma evalRadix_lt_of_msd {Y d : ℕ} (x y : Fin d → ℕ)
    (hx : ∀ i, x i < Y) (pos : Fin d)
    (hgt : ∀ i : Fin d, pos < i → x i = y i) (hlt : x pos < y pos) :
    evalRadix Y x < evalRadix Y y := by
  classical
  have hsplit (f : Fin d → ℕ) : evalRadix Y f =
      (∑ i ∈ Finset.univ.filter (· < pos), Y ^ i.val * f i) + Y ^ pos.val * f pos +
      (∑ i ∈ Finset.univ.filter (pos < ·), Y ^ i.val * f i) := by
    rw [evalRadix, ← Finset.sum_filter_add_sum_filter_not Finset.univ (pos < ·), add_comm]
    congr 1
    have hle : Finset.univ.filter (fun i : Fin d => ¬ pos < i) =
        insert pos (Finset.univ.filter (· < pos)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; omega
    rw [hle, Finset.sum_insert (by simp), add_comm]
  rw [hsplit x, hsplit y]
  have hhi : ∑ i ∈ Finset.univ.filter (pos < ·), Y ^ i.val * x i =
      ∑ i ∈ Finset.univ.filter (pos < ·), Y ^ i.val * y i :=
    Finset.sum_congr rfl fun i hi => by rw [hgt i (Finset.mem_filter.mp hi).2]
  have hlo : ∑ i ∈ Finset.univ.filter (· < pos), Y ^ i.val * x i < Y ^ pos.val := by
    have heq : ∑ i ∈ Finset.univ.filter (· < pos), Y ^ i.val * x i =
        evalRadix Y (fun j : Fin pos.val => x ⟨j.val, j.isLt.trans pos.isLt⟩) := by
      rw [evalRadix]
      refine Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin pos.val))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, j.isLt.trans pos.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [heq]; exact evalRadix_lt _ fun j => hx _
  have hmid : Y ^ pos.val + Y ^ pos.val * x pos ≤ Y ^ pos.val * y pos := by
    calc Y ^ pos.val + Y ^ pos.val * x pos = Y ^ pos.val * (x pos + 1) := by ring
      _ ≤ Y ^ pos.val * y pos := Nat.mul_le_mul_left _ hlt
  omega

private lemma digit_pow_eq_zero {Y d k : ℕ} (hY : 0 < Y) (hk : k < d) :
    digit Y k (Y ^ d) = 0 := by
  have hd : d = k + (d - k - 1 + 1) := by omega
  rw [digit, hd, pow_add, Nat.mul_div_cancel_left _ (pow_pos hY k), pow_succ, Nat.mul_mod_left]

private lemma boxSet_unique {Y d ℓ : ℕ} (hY : 0 < Y) (hℓ : ℓ ≤ Y ^ d) {p₁ p₂ : Fin d}
    {y : Fin d → ℕ} (h₁ : y ∈ boxSet Y d ℓ p₁) (h₂ : y ∈ boxSet Y d ℓ p₂) : p₁ = p₂ := by
  by_contra hne
  wlog hlt : p₁ < p₂ generalizing p₁ p₂
  · exact this h₂ h₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  rcases hℓ.lt_or_eq with hltℓ | rfl
  · have hm₁ := (Fintype.mem_piFinset.mp h₁) p₂
    have hm₂ := (Fintype.mem_piFinset.mp h₂) p₂
    simp only [boxInterval, hlt, ↓reduceIte, lt_irrefl, Finset.mem_singleton, Finset.mem_range,
      boxBound_eq_digit hltℓ] at hm₁ hm₂
    omega
  · have hm₁ := (Fintype.mem_piFinset.mp h₁) p₁
    have hnot : p₁.val + 1 ≠ d := by omega
    simp only [boxInterval, lt_irrefl, ↓reduceIte, Finset.mem_range, boxBound, hnot,
      digit_pow_eq_zero hY p₁.isLt] at hm₁
    omega

private lemma evalRadix_lt_of_box {Y d ℓ : ℕ} (hY : 0 < Y) (hℓ : ℓ ≤ Y ^ d) {pos : Fin d}
    {y : Fin d → ℕ} (hy : y ∈ boxSet Y d ℓ pos) : evalRadix Y y < ℓ := by
  rcases hℓ.lt_or_eq with hltℓ | rfl
  · rw [← evalRadix_radixDigits hltℓ]
    refine evalRadix_lt_of_msd y (radixDigits Y d ℓ) (mem_boxSet_lt hY hltℓ.le hy) pos ?_ ?_
    · intro i hi
      have hm := (Fintype.mem_piFinset.mp hy) i
      simpa [boxInterval, hi, radixDigits] using hm
    · have hm := (Fintype.mem_piFinset.mp hy) pos
      simpa [boxInterval, lt_irrefl, boxBound_eq_digit hltℓ, radixDigits] using hm
  · exact evalRadix_lt y (mem_boxSet_lt hY le_rfl hy)

private lemma exists_box_of_lt {Y d ℓ j : ℕ} (hY : 0 < Y) (hd : 1 ≤ d) (hℓ : ℓ ≤ Y ^ d)
    (hj : j < ℓ) : ∃ pos : Fin d, radixDigits Y d j ∈ boxSet Y d ℓ pos := by
  classical
  rcases hℓ.lt_or_eq with hltℓ | rfl
  · let S := Finset.univ.filter fun i : Fin d => digit Y i.val j ≠ digit Y i.val ℓ
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hEq : radixDigits Y d j = radixDigits Y d ℓ := by
        funext i
        by_contra hdiff
        have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdiff⟩
        simp [hempty] at this
      have := evalRadix_radixDigits (hj.trans hltℓ)
      rw [hEq, evalRadix_radixDigits hltℓ] at this
      omega
    refine ⟨S.max' hne, Fintype.mem_piFinset.mpr fun i => ?_⟩
    set pos := S.max' hne
    have hgt : ∀ k : Fin d, pos < k → digit Y k.val j = digit Y k.val ℓ := by
      intro k hk
      by_contra hdiff
      exact not_lt_of_ge (Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hdiff⟩)) hk
    simp only [boxInterval]
    split_ifs with h1 h2
    · exact Finset.mem_singleton.mpr (hgt i h1)
    · subst h2
      rw [Finset.mem_range, boxBound_eq_digit hltℓ]
      have hne_pos : digit Y pos.val j ≠ digit Y pos.val ℓ :=
        (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
      rcases Nat.lt_or_gt_of_ne hne_pos with hlt | hgt'
      · exact hlt
      · exfalso
        have hlt_rev := evalRadix_lt_of_msd (radixDigits Y d ℓ) (radixDigits Y d j)
          (fun k => Nat.mod_lt _ hY) pos (fun k hk => (hgt k hk).symm) hgt'
        rw [evalRadix_radixDigits hltℓ, evalRadix_radixDigits (hj.trans hltℓ)] at hlt_rev
        omega
    · exact Finset.mem_range.mpr (Nat.mod_lt _ hY)
  · refine ⟨⟨d - 1, by omega⟩, Fintype.mem_piFinset.mpr fun i => ?_⟩
    simp only [boxInterval]
    split_ifs with h1 h2
    · exfalso; exact absurd h1 (by simp [Fin.lt_def]; omega)
    · have hpow : Y ^ d = Y ^ (d - 1) * Y := by rw [← pow_succ]; congr 1; omega
      have hbd : boxBound Y d (Y ^ d) ⟨d - 1, by omega⟩ = Y := by
        simp only [boxBound, show d - 1 + 1 = d by omega, ↓reduceIte, hpow,
          Nat.mul_div_cancel_left _ (pow_pos hY _)]
      rw [Finset.mem_range, hbd]
      exact Nat.mod_lt _ hY
    · exact Finset.mem_range.mpr (Nat.mod_lt _ hY)

theorem boxPartition_sum_eq {M : Type*} [AddCommMonoid M]
    {Y d ℓ : ℕ} (hY : 2 ≤ Y) (hd : 1 ≤ d) (hℓ : ℓ ≤ Y ^ d) (F : ℕ → M) :
    ∑ pos : Fin d, ∑ y ∈ boxSet Y d ℓ pos, F (evalRadix Y y) =
      ∑ j ∈ Finset.range ℓ, F j := by
  have hYpos : 0 < Y := by omega
  have hsig : ∑ pos : Fin d, ∑ y ∈ boxSet Y d ℓ pos, F (evalRadix Y y) =
      ∑ p ∈ Finset.univ.sigma (boxSet Y d ℓ), F (evalRadix Y p.2) :=
    (Finset.sum_sigma Finset.univ (boxSet Y d ℓ) (fun p => F (evalRadix Y p.2))).symm
  rw [hsig]
  refine Finset.sum_bij (fun p _ => evalRadix Y p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact Finset.mem_range.mpr (evalRadix_lt_of_box hYpos hℓ (Finset.mem_sigma.mp hp).2)
  · intro p₁ hp₁ p₂ hp₂ hEq
    dsimp only at hEq
    have h₁ := (Finset.mem_sigma.mp hp₁).2
    have h₂ := (Finset.mem_sigma.mp hp₂).2
    have hy : p₁.2 = p₂.2 := by
      rw [← radixDigits_evalRadix hYpos p₁.2 (mem_boxSet_lt hYpos hℓ h₁),
          ← radixDigits_evalRadix hYpos p₂.2 (mem_boxSet_lt hYpos hℓ h₂), hEq]
    exact Sigma.ext (boxSet_unique hYpos hℓ h₁ (hy ▸ h₂)) (heq_of_eq hy)
  · intro j hj
    obtain ⟨pos, hpos⟩ := exists_box_of_lt hYpos hd hℓ (Finset.mem_range.mp hj)
    exact ⟨⟨pos, radixDigits Y d j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hpos⟩,
      evalRadix_radixDigits ((Finset.mem_range.mp hj).trans_le hℓ)⟩

end LHalf2.BoxPartition
