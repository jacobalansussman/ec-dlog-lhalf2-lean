import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Theorem P: Multidimensional Box Weyl Sum Barriers Blocking `α < 1/2`

Formalizes the five exact combinatorial and analytic barriers blocking sub-`1/2`
parallelotope/dyadic Weyl sum reductions:

1. **Exact Parallelotope Full Recurrence (`Tfull_eq`):**
   `Tfull k L = (1 + 2 * L) ^ k`.
2. **Facets-Only Recurrence & Exact `d!` Destruction (`Tfac_closed_form`,
   `Tfac_ge_factorial_choose`):**
   `Tfac k L = ∑ j ∈ range (k + 1), choose L j * 2 ^ j * descFactorial k j`,
   implying `2 ^ k * k! * choose L k ≤ Tfac k L`.
3. **Fixed-Order Peeling Equivalence (`Tpeel_eq`, `Tfixed_eq`, `Tpeel_eq_Tfull`):**
   Peeling facets in a fixed coordinate order `1, ..., d` yields exact `(1 + 2 * L) ^ d`
   with zero `1 / d!` gain.
4. **Universal Scale-Entropy Conservation Law (`scale_entropy_conservation`):**
   For any `1 < M`, `2 ≤ Y`, `0 < d`,
   `M ^ (d * logb M (logb 2 Y)) = (logb 2 Y) ^ d`.
5. **Heisenberg Giant-Step Uncertainty Floor (`heisenberg_giant_step_floor`,
   `heisenberg_giant_step_pow`):**
   For every `1 < c`, `exp 1 ≤ c / log c`, and for `1 < Y`, `0 ≤ d`,
   `(exp 1 * log Y) ^ d ≤ (c * logb c Y) ^ d`.
-/

namespace LHalf2CompactV4.AlphaWeylBarriers

open scoped BigOperators

/-! ### 1. Exact Parallelotope Full Recurrence -/

/-- Full parallelotope face-peeling recurrence in dimension `k` and dyadic depth `L`. -/
def Tfull : ℕ → ℕ → ℕ
  | _, 0 => 1
  | k, L + 1 => ∑ s ∈ Finset.range (k + 1), Nat.choose k s * 2 ^ s * Tfull (k - s) L

/-- Exact closed form for the full parallelotope peeling recurrence. -/
theorem Tfull_eq (k L : ℕ) : Tfull k L = (1 + 2 * L) ^ k := by
  induction L generalizing k with
  | zero => simp [Tfull]
  | succ L ih =>
    simp only [Tfull, ih]
    have h : 1 + 2 * (L + 1) = 2 + (1 + 2 * L) := by ring
    rw [h, add_pow]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Nat.cast_id]
    ring

/-! ### 2. Facets-Only Recurrence & Exact `d!` Destruction -/

/-- Facets-only parallelotope peeling recurrence in dimension `k` and dyadic depth `L`. -/
def Tfac : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 1
  | k + 1, L + 1 => Tfac (k + 1) L + 2 * (k + 1) * Tfac k L

private lemma descFactorial_succ_succ (k j : ℕ) :
    Nat.descFactorial (k + 1) (j + 1) = (k + 1) * Nat.descFactorial k j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ (k + 1) (j + 1), ih, Nat.descFactorial_succ k j, Nat.succ_sub_succ]
    ring

/-- Exact closed form for the facets-only peeling recurrence. -/
theorem Tfac_closed_form (k L : ℕ) :
    Tfac k L = ∑ j ∈ Finset.range (k + 1), Nat.choose L j * 2 ^ j * Nat.descFactorial k j := by
  induction L generalizing k with
  | zero =>
    rw [Tfac, Finset.sum_range_succ']
    simp
  | succ L ih =>
    cases k with
    | zero => simp [Tfac]
    | succ k =>
      rw [Tfac, ih (k + 1), ih k, Finset.mul_sum]
      rw [Finset.sum_range_succ' (n := k + 1), Finset.sum_range_succ' (n := k + 1)]
      simp only [Nat.choose_zero_right, pow_zero, Nat.descFactorial_zero, mul_one]
      rw [add_right_comm, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, descFactorial_succ_succ]
      ring

/-- Lower bound extracting the `j = k` term, exposing the exact `2^k · k! · C(L, k)` barrier. -/
theorem Tfac_ge_factorial_choose (k L : ℕ) :
    2 ^ k * Nat.factorial k * Nat.choose L k ≤ Tfac k L := by
  rw [Tfac_closed_form]
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have hle := Finset.single_le_sum
    (f := fun j => Nat.choose L j * 2 ^ j * Nat.descFactorial k j)
    (fun _ _ => Nat.zero_le _) hmem
  have heq : 2 ^ k * Nat.factorial k * Nat.choose L k =
      Nat.choose L k * 2 ^ k * Nat.descFactorial k k := by
    rw [Nat.descFactorial_self]
    ring
  exact heq ▸ hle

/-! ### 3. Fixed-Order Peeling Equivalence -/

/-- Direct fixed-order peeling recurrence across `k` coordinates of dyadic depth `L`. -/
def Tfixed (L : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (1 + 2 * L) * Tfixed L k

/-- Exact closed form for `Tfixed`. -/
theorem Tfixed_eq (L k : ℕ) : Tfixed L k = (1 + 2 * L) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Tfixed, ih, pow_succ']

/-- One-coordinate-at-a-time facet peeling recurrence in fixed coordinate order `1, ..., k`. -/
def Tpeel (L : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, 0 => Tpeel L k L
  | k + 1, r + 1 => Tpeel L (k + 1) r + 2 * Tpeel L k L

/-- Peeling `r` dyadic levels on the active coordinate multiplies the subproblem count by `1 + 2r`. -/
theorem Tpeel_step_eq (L k r : ℕ) : Tpeel L (k + 1) r = (1 + 2 * r) * Tpeel L k L := by
  induction r with
  | zero => simp [Tpeel]
  | succ r ih =>
    rw [Tpeel, ih]
    ring

/-- Fixed-order coordinate peeling yields the exact `(1 + 2 * L) ^ k` count with zero `1 / k!` win. -/
theorem Tpeel_eq (L k : ℕ) : Tpeel L k L = (1 + 2 * L) ^ k := by
  induction k with
  | zero => simp [Tpeel]
  | succ k ih => rw [Tpeel_step_eq, ih, pow_succ']

/-- Fixed-order one-coordinate peeling equals `Tfixed`. -/
theorem Tpeel_eq_Tfixed (L k : ℕ) : Tpeel L k L = Tfixed L k := by
  rw [Tpeel_eq, Tfixed_eq]

/-- Fixed-order peeling is identically equal to the full parallelotope recurrence `Tfull`. -/
theorem Tpeel_eq_Tfull (L k : ℕ) : Tpeel L k L = Tfull k L := by
  rw [Tpeel_eq, Tfull_eq]

/-! ### 4. Universal Scale-Entropy Conservation Law -/

/-- Changing the dyadic splitting base `M > 1` conserves the entropy `(log₂ Y) ^ d`. -/
theorem scale_entropy_conservation {M Y d : ℝ} (hM : 1 < M) (hY : 2 ≤ Y) (hd : 0 < d) :
    M ^ (d * Real.logb M (Real.logb 2 Y)) = (Real.logb 2 Y) ^ d := by
  have _ := hd
  have hMpos : 0 < M := by linarith
  have hMne : M ≠ 1 := ne_of_gt hM
  have hLge : (1 : ℝ) ≤ Real.logb 2 Y := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hY
  have hLpos : 0 < Real.logb 2 Y := by linarith
  rw [mul_comm, Real.rpow_mul hMpos.le, Real.rpow_logb hMpos hMne hLpos]

/-! ### 5. Heisenberg Giant-Step Uncertainty Floor -/

/-- Optimal base-`c` giant-step factor is bounded below by `e`: `exp 1 ≤ c / log c` for all `c > 1`. -/
theorem heisenberg_giant_step_floor {c : ℝ} (hc : 1 < c) :
    Real.exp 1 ≤ c / Real.log c := by
  have hc0 : 0 < c := by linarith
  have hlog : 0 < Real.log c := Real.log_pos hc
  have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hstep : Real.log c ≤ Real.exp (Real.log c - 1) := by
    have h := Real.add_one_le_exp (Real.log c - 1)
    linarith
  rw [Real.exp_sub, Real.exp_log hc0] at hstep
  have hmul : Real.exp 1 * Real.log c ≤ c := by
    have h := (le_div_iff₀ hexp1).mp hstep
    linarith
  exact (le_div_iff₀ hlog).mpr hmul

/-- `d`-dimensional giant-step uncertainty floor (real exponent `d ≥ 0`). -/
theorem heisenberg_giant_step_pow {c Y d : ℝ} (hc : 1 < c) (hY : 1 < Y) (hd : 0 ≤ d) :
    (Real.exp 1 * Real.log Y) ^ d ≤ (c * Real.logb c Y) ^ d := by
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hbase : Real.exp 1 * Real.log Y ≤ c * Real.logb c Y := by
    have hrew : c * Real.logb c Y = (c / Real.log c) * Real.log Y := by
      rw [Real.logb]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (heisenberg_giant_step_floor hc) hlogY.le
  exact Real.rpow_le_rpow (mul_nonneg (Real.exp_pos 1).le hlogY.le) hbase hd

/-- `d`-dimensional giant-step uncertainty floor (natural exponent `d : ℕ`). -/
theorem heisenberg_giant_step_nat_pow {c Y : ℝ} (hc : 1 < c) (hY : 1 < Y) (d : ℕ) :
    (Real.exp 1 * Real.log Y) ^ d ≤ (c * Real.logb c Y) ^ d := by
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hbase : Real.exp 1 * Real.log Y ≤ c * Real.logb c Y := by
    have hrew : c * Real.logb c Y = (c / Real.log c) * Real.log Y := by
      rw [Real.logb]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (heisenberg_giant_step_floor hc) hlogY.le
  exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos 1).le hlogY.le) hbase d

/-! ### Master Theorem P Summary -/

/-- **Theorem P (`AlphaWeylBarriers`):** Combined box Weyl sum barriers blocking `α < 1/2`. -/
theorem theorem_P_alpha_weyl_barriers :
    (∀ k L : ℕ, Tfull k L = (1 + 2 * L) ^ k) ∧
    (∀ k L : ℕ, Tfac k L = ∑ j ∈ Finset.range (k + 1),
      Nat.choose L j * 2 ^ j * Nat.descFactorial k j) ∧
    (∀ k L : ℕ, 2 ^ k * Nat.factorial k * Nat.choose L k ≤ Tfac k L) ∧
    (∀ L k : ℕ, Tpeel L k L = (1 + 2 * L) ^ k ∧ Tfixed L k = (1 + 2 * L) ^ k) ∧
    (∀ M Y d : ℝ, 1 < M → 2 ≤ Y → 0 < d →
      M ^ (d * Real.logb M (Real.logb 2 Y)) = (Real.logb 2 Y) ^ d) ∧
    (∀ c : ℝ, 1 < c → Real.exp 1 ≤ c / Real.log c) ∧
    (∀ c Y d : ℝ, 1 < c → 1 < Y → 0 ≤ d →
      (Real.exp 1 * Real.log Y) ^ d ≤ (c * Real.logb c Y) ^ d) :=
  ⟨Tfull_eq, Tfac_closed_form, Tfac_ge_factorial_choose,
   fun L k => ⟨Tpeel_eq L k, Tfixed_eq L k⟩,
   fun _ _ _ hM hY hd => scale_entropy_conservation hM hY hd,
   fun _ hc => heisenberg_giant_step_floor hc,
   fun _ _ _ hc hY hd => heisenberg_giant_step_pow hc hY hd⟩

end LHalf2CompactV4.AlphaWeylBarriers
