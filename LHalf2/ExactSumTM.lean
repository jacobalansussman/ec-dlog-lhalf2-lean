import LHalf2.ExactSumTM_P2

/-!
# Kiltz Lemma 2.1 Multi-Box `TM0` Complexity & Unconditional `L[1/2, 2]` Rate (`ExactSumTM`)

Composes `LHalf2.ExactSumTM_P2` with `LHalf2.RateTwo`:
1. `kiltz_boxes_tm0_total_time_and_space`: total single-tape `TM0` steps across all `≤ dTwo n` boxes
   is `≤ overheadTwo (innerTM0TimeConst C_in + 4) n * nodeTimeTwo n`, with peak working space
   `≤ overheadTwo (innerSpaceConst C_in) n`.
2. `kiltzSumClock` & `lemma_2_1_rate_two`: unconditionally proves
   `ECSolve.Specification.rate (kiltzSumClock C_in) 2` and shows `kiltzSumClock C_in q` dominates
   `totalBoxTM0Steps` for every `16 ≤ bits q`.
-/

namespace LHalf2.ExactSumTM

open Finset BigOperators Real Filter
open ECSolve.TraceCRT.BinaryPT
open ECIdentity.Rate
open Sqrt12.NodeTypes Sqrt12.InnerMachine
open LHalf2.RateTwo LHalf2.SingleLevelLayout

/-- **Total Single-Tape `TM0` Step Count & Peak Working Space (`kiltz_boxes_tm0_total_time_and_space`):**
For every `n ≥ 16` and every interval sum instance satisfying `KiltzIntervalBudget`:
- The fixed single-tape `TM0` machine `M` evaluates every nonempty box `inp ∈ boxInputs` with
  exact output `encode (nodeTargetRem inp)` in `singleBoxTM0Steps inp` steps,
- Total single-tape `TM0` steps across all `≤ dTwo n` boxes is
  `≤ overheadTwo (innerTM0TimeConst C_in + 4) n * nodeTimeTwo n`,
- Peak working space across all `≤ dTwo n` boxes is `≤ overheadTwo (innerSpaceConst C_in) n`. -/
theorem kiltz_boxes_tm0_total_time_and_space :
    ∃ a s : ℕ, ∃ M : Turing.TM0.Machine (Fin (a + 3)) (Fin (s + 1)),
      ∀ {n ℓ p e m : ℕ} {C_in : ℝ} {fRem : List ℕ} {bases : List BaseTermData}
        {totalExpBound : ℕ} (_hn : 16 ≤ n)
        (_B : KiltzIntervalBudget n ℓ C_in p e m fRem bases totalExpBound),
        (∀ inp ∈ boxInputs n ℓ p e m fRem bases totalExpBound,
          ECSolve.Specification.halts M (encode inp).bits (encode (nodeTargetRem inp)).bits
            (singleBoxTM0Steps inp)) ∧
        (totalBoxTM0Steps n ℓ p e m fRem bases totalExpBound : ℝ) ≤
          overheadTwo (innerTM0TimeConst C_in + 4) n * nodeTimeTwo n ∧
        (peakBoxSpace n ℓ p e m fRem bases totalExpBound : ℝ) ≤
          overheadTwo (innerSpaceConst C_in) n := by
  obtain ⟨a, s, M, hM⟩ := kiltzBox_inner_halts_correct
  refine ⟨a, s, M, fun {n ℓ p e m} {C_in} {fRem} {bases} {totalExpBound} hn B => ?_⟩
  have hper : ∀ inp ∈ boxInputs n ℓ p e m fRem bases totalExpBound,
      ECSolve.Specification.halts M (encode inp).bits (encode (nodeTargetRem inp)).bits (singleBoxTM0Steps inp) ∧
      (innerSpace inp : ℝ) ≤ overheadTwo (innerSpaceConst C_in) n ∧
      (singleBoxTM0Steps inp : ℝ) ≤ overheadTwo (innerTM0TimeConst C_in) n * nodeTimeTwo n := by
    intro inp hinp; simp only [boxInputs, List.mem_map, nonemptyBoxes, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq] at hinp
    obtain ⟨pos, hpos, rfl⟩ := hinp
    obtain ⟨_, hh, hs, ht⟩ := hM hn (B.boxBudget hn hpos)
    exact ⟨hh, hs, ht⟩
  refine ⟨fun inp h => (hper inp h).1, ?_, ?_⟩
  · have hsum_le : ∀ l : List NodeInput, (∀ inp ∈ l, (singleBoxTM0Steps inp : ℝ) ≤
        overheadTwo (innerTM0TimeConst C_in) n * nodeTimeTwo n) →
        ((l.map singleBoxTM0Steps).sum : ℝ) ≤
        (l.length : ℝ) * (overheadTwo (innerTM0TimeConst C_in) n * nodeTimeTwo n) := by
      intro l hl; induction l with
      | nil => simp
      | cons x rs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [add_mul, one_mul]
        linarith only [hl x List.mem_cons_self, ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
    have h1 := hsum_le (boxInputs n ℓ p e m fRem bases totalExpBound) fun inp h => (hper inp h).2.2
    have hlen : ((boxInputs n ℓ p e m fRem bases totalExpBound).length : ℝ) ≤ overheadTwo 4 n := by
      have hle : (boxInputs n ℓ p e m fRem bases totalExpBound).length ≤ dTwo n := by
        simpa [boxInputs] using nonemptyBoxes_length_le n ℓ
      have hd3 : (dTwo n : ℝ) ≤ 3 * √(n : ℝ) := dTwo_le_three_sqrt (by omega)
      have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
      have h4 : 3 * √(n : ℝ) ≤ (2 : ℝ) ^ (4 * √(n : ℝ)) := by
        have h1' : (2 : ℝ) ^ (4 * √(n : ℝ)) = Real.exp (4 * √(n : ℝ) * Real.log 2) := by
          rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
        have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
        have harg : 4 * √(n : ℝ) * 0.69 ≤ 4 * √(n : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
        have hexp2 := Real.sum_le_exp_of_nonneg (show 0 ≤ 4 * √(n : ℝ) * Real.log 2 by positivity) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
          Nat.cast_one, div_one, zero_add] at hexp2
        rw [h1']; nlinarith only [hexp2, harg, hsq4]
      exact (by exact_mod_cast hle : ((boxInputs n ℓ p e m fRem bases totalExpBound).length : ℝ) ≤ (dTwo n : ℝ)).trans
        (hd3.trans h4)
    have hnn : 0 ≤ overheadTwo (innerTM0TimeConst C_in) n * nodeTimeTwo n :=
      mul_nonneg (overheadTwo_pos _ _).le (by unfold nodeTimeTwo; positivity)
    calc (totalBoxTM0Steps n ℓ p e m fRem bases totalExpBound : ℝ)
        ≤ overheadTwo 4 n * (overheadTwo (innerTM0TimeConst C_in) n * nodeTimeTwo n) :=
          h1.trans (mul_le_mul_of_nonneg_right hlen hnn)
      _ = overheadTwo (innerTM0TimeConst C_in + 4) n * nodeTimeTwo n := by
          rw [← mul_assoc, overheadTwo_mul]; congr 2; ring
  · have hfold : ∀ (l : List NodeInput) (init : ℕ),
        (init : ℝ) ≤ overheadTwo (innerSpaceConst C_in) n →
        (∀ inp ∈ l, (innerSpace inp : ℝ) ≤ overheadTwo (innerSpaceConst C_in) n) →
        (((l.map innerSpace).foldl max init : ℕ) : ℝ) ≤ overheadTwo (innerSpaceConst C_in) n := by
      intro l; induction l with
      | nil => intro init hi _; exact hi
      | cons x rs ih =>
        intro init hi hl
        simp only [List.map_cons, List.foldl_cons]
        exact ih (max init (innerSpace x))
          (by rw [Nat.cast_max]; exact max_le hi (hl x List.mem_cons_self))
          (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    exact hfold _ 0 (by simp [(overheadTwo_pos _ _).le]) fun inp h => (hper inp h).2.1

/-- Canonical `L[1/2, 2]` step clock for Kiltz Lemma 2.1 exact-sum evaluation at budget `C_in`. -/
noncomputable def kiltzSumClock (C_in : ℝ) (q : ℕ) : ℕ :=
  clockTwo (fun q => ⌈overheadTwo (innerTM0TimeConst C_in + 4) (bits q) * nodeTimeTwo (bits q)⌉₊) q

/-- **Lemma 2.1 Unconditional `L[1/2, 2]` Rate Theorem (`lemma_2_1_rate_two`):**
For every uniform input-budget constant `C_in ≥ 15`, `kiltzSumClock C_in` unconditionally achieves
`ECSolve.Specification.rate (kiltzSumClock C_in) 2` (`Tendsto (log (clock q) / √(log q * log log q)) → 2`
and `∀ ε > 0, ∀ᶠ q, clock q ≤ exp ((2 + ε) * √(log q * log log q))`) and dominates the exact
single-tape `TM0` step count `totalBoxTM0Steps` for every `q` with `16 ≤ bits q`. -/
theorem lemma_2_1_rate_two {C_in : ℝ} (hC : 15 ≤ C_in) :
    ECSolve.Specification.rate (kiltzSumClock C_in) 2 ∧
    ∀ {q ℓ p e m : ℕ} {fRem : List ℕ} {bases : List BaseTermData} {totalExpBound : ℕ},
      16 ≤ bits q →
      KiltzIntervalBudget (bits q) ℓ C_in p e m fRem bases totalExpBound →
      totalBoxTM0Steps (bits q) ℓ p e m fRem bases totalExpBound ≤ kiltzSumClock C_in q := by
  have hcost : ∀ᶠ q in atTop,
      ((⌈overheadTwo (innerTM0TimeConst C_in + 4) (bits q) * nodeTimeTwo (bits q)⌉₊ : ℕ) : ℝ) ≤
        overheadTwo (innerTM0TimeConst C_in + 5) (bits q) * nodeTimeTwo (bits q) := by
    filter_upwards [eventually_ge_atTop (2 ^ 16)] with q hq
    have hb16 : 16 ≤ bits q := by
      unfold bits
      have : 16 ≤ Nat.clog 2 q := by simpa using Nat.clog_mono_right 2 hq
      omega
    have hnn : 0 ≤ overheadTwo (innerTM0TimeConst C_in + 4) (bits q) * nodeTimeTwo (bits q) :=
      mul_nonneg (overheadTwo_pos _ _).le (by unfold nodeTimeTwo; positivity)
    have h1 : (1 : ℝ) ≤ overheadTwo (innerTM0TimeConst C_in + 4) (bits q) * nodeTimeTwo (bits q) := by
      have hTm_nn : 0 ≤ innerTM0TimeConst C_in + 4 := by
        unfold innerTM0TimeConst innerTimeConst innerSpaceConst widthBudgetConst
        have hK1 : (1 : ℝ) ≤ 4 * (budgetLogConst C_in : ℝ) + 60 := by
          linarith only [Nat.cast_nonneg (α := ℝ) (budgetLogConst C_in)]
        have hlog_nn : 0 ≤ logb 2 (4 * (budgetLogConst C_in : ℝ) + 60) := Real.logb_nonneg (by norm_num) hK1
        have h1' : 0 ≤ (4 * C_in + 3820 + 256 * ((2 * budgetLogConst C_in + 90 : ℕ) : ℝ) + 2) := by
          linarith only [hC, Nat.cast_nonneg (α := ℝ) (2 * budgetLogConst C_in + 90)]
        have h2' := mul_nonneg h1' (Nat.cast_nonneg (α := ℝ) (Classical.choose innerTime_bound : ℕ))
        have h3' := mul_nonneg h1' (Nat.cast_nonneg (α := ℝ) (Classical.choose innerSpace_poly : ℕ))
        linarith only [h2', h3', hC, hlog_nn]
      have hnode1 : (1 : ℝ) ≤ nodeTimeTwo (bits q) := by
        unfold nodeTimeTwo
        have hY1 : (1 : ℝ) ≤ (YTwo (bits q) : ℝ) := by exact_mod_cast YTwo_pos (bits q)
        exact one_le_mul_of_one_le_of_one_le (by nlinarith only [hY1])
          (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ bits q)) (by positivity))
      exact one_le_mul_of_one_le_of_one_le (one_le_overheadTwo hTm_nn) hnode1
    have h2o : (2 : ℝ) ≤ overheadTwo 1 (bits q) := two_le_overheadTwo le_rfl (by omega)
    calc ((⌈overheadTwo (innerTM0TimeConst C_in + 4) (bits q) * nodeTimeTwo (bits q)⌉₊ : ℕ) : ℝ)
        ≤ 2 * (overheadTwo (innerTM0TimeConst C_in + 4) (bits q) * nodeTimeTwo (bits q)) := by
          linarith only [Nat.ceil_lt_add_one hnn, h1]
      _ ≤ overheadTwo 1 (bits q) * (overheadTwo (innerTM0TimeConst C_in + 4) (bits q) * nodeTimeTwo (bits q)) :=
          mul_le_mul_of_nonneg_right h2o hnn
      _ = overheadTwo (innerTM0TimeConst C_in + 5) (bits q) * nodeTimeTwo (bits q) := by
          rw [← mul_assoc, overheadTwo_mul]; congr 2; ring
  obtain ⟨hdom, hrate⟩ := rate_two_of_nodeTime hcost
  refine ⟨hrate, fun {q ℓ p e m} {fRem} {bases} {totalExpBound} hq B => ?_⟩
  obtain ⟨_, _, _, hM⟩ := kiltz_boxes_tm0_total_time_and_space
  have hsteps := (hM hq B).2.1
  have hceil : totalBoxTM0Steps (bits q) ℓ p e m fRem bases totalExpBound ≤
      ⌈overheadTwo (innerTM0TimeConst C_in + 4) (bits q) * nodeTimeTwo (bits q)⌉₊ := by
    have : (totalBoxTM0Steps (bits q) ℓ p e m fRem bases totalExpBound : ℝ) ≤
        (⌈overheadTwo (innerTM0TimeConst C_in + 4) (bits q) * nodeTimeTwo (bits q)⌉₊ : ℝ) :=
      hsteps.trans (Nat.le_ceil _)
    exact_mod_cast this
  exact hceil.trans (hdom q)

end LHalf2.ExactSumTM
