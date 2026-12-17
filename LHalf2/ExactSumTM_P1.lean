import LHalf2.ExactSumWidth
import Sqrt12.InnerMachine

/-!
# Single-Box Exact-Sum Inner Machine & Single-Tape `TM0` Bounds (`ExactSumTM_P1`)

Connects `buildKiltzNodeInput` to `Sqrt12.InnerMachine` and `Sqrt12.TwoZoneTape`:
1. `kiltz_inner_loops_le`: combines the `Y^2` frequency product and `n^(d/2)` scale-group product
   into `overheadTwo (C₁ + C₂) n * nodeTimeTwo n`.
2. `kiltzBox_inner_space_le_overhead`: `(innerSpace inp : ℝ) ≤ overheadTwo (innerSpaceConst C_in) n`.
3. `kiltzBox_inner_time_le_nodeTimeTwo`: `(innerTime inp : ℝ) ≤ overheadTwo (innerTimeConst C_in) n * nodeTimeTwo n`.
4. `kiltzSingleBox_tm0_spec` & `kiltzBox_inner_halts_correct`: `Sqrt12.InnerMachine.innerMachine`
   (and its compiled single-tape `TM0` `kiltzSingleBoxSystem`) halts on `encode inp` with exact
   output `encode (nodeTargetRem inp)` in `≤ overheadTwo _ n * nodeTimeTwo n` single-tape `TM0` steps.
-/

namespace LHalf2.ExactSumTM

open Finset BigOperators Real
open ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECIdentity.Rate
open Sqrt12.NodeTypes Sqrt12.JointWindowPT Sqrt12.InnerStepPT Sqrt12.InnerMachine
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL
open LHalf2.RateTwo LHalf2.SingleLevelLayout

theorem kiltz_inner_loops_le {n : ℕ} {C₁ C₂ F G : ℝ}
    (hF : F ≤ overheadTwo C₁ n * (YTwo n : ℝ) ^ 2)
    (hG : G ≤ overheadTwo C₂ n * (n : ℝ) ^ ((dTwo n : ℝ) / 2))
    (hG_nn : 0 ≤ G) :
    F * G ≤ overheadTwo (C₁ + C₂) n * nodeTimeTwo n := by
  have h1 := mul_le_mul hF hG hG_nn (mul_nonneg (overheadTwo_pos _ _).le (sq_nonneg _))
  refine h1.trans_eq ?_
  unfold nodeTimeTwo
  rw [← overheadTwo_mul]; ring

noncomputable def innerSpaceConst (C_in : ℝ) : ℝ :=
  (widthBudgetConst C_in + 2) * ((Classical.choose innerSpace_poly : ℕ) : ℝ)

noncomputable def innerTimeConst (C_in : ℝ) : ℝ :=
  let K_c := budgetLogConst C_in
  (widthBudgetConst C_in + 2) * ((Classical.choose innerTime_bound : ℕ) : ℝ) +
    (C_in + 230) + (4 * logb 2 (4 * (K_c : ℝ) + 60) + 16)

noncomputable def innerTM0TimeConst (C_in : ℝ) : ℝ :=
  innerTimeConst C_in + 2 * innerSpaceConst C_in + 20

private lemma width_add_two_le_overhead {n : ℕ} (hn : 16 ≤ n) {C_in : ℝ} {S : KiltzBoxSpec}
    {p e m : ℕ} {fRem : List ℕ} {bases : List BaseTermData} {totalExpBound : ℕ}
    (B : KiltzBoxInputBudget n C_in S p e m fRem bases totalExpBound) :
    ((encode (buildKiltzNodeInput S p e m fRem bases totalExpBound)).width + 2 : ℝ) ≤
      overheadTwo (widthBudgetConst C_in + 2) n := by
  have hw := kiltzBox_width_le_overhead hn B
  have h2o : (2 : ℝ) ≤ overheadTwo 2 n := two_le_overheadTwo (by norm_num) (by omega)
  have hCW_nn : 0 ≤ widthBudgetConst C_in := by
    unfold widthBudgetConst; linarith only [B.hC, Nat.cast_nonneg (α := ℝ) (2 * budgetLogConst C_in + 90)]
  have h2le : (2 : ℝ) ≤ overheadTwo (widthBudgetConst C_in) n :=
    two_le_overheadTwo (by unfold widthBudgetConst; linarith only [B.hC, Nat.cast_nonneg (α := ℝ) (2 * budgetLogConst C_in + 90)]) (by omega)
  calc ((encode (buildKiltzNodeInput S p e m fRem bases totalExpBound)).width : ℝ) + 2
      ≤ 2 * overheadTwo (widthBudgetConst C_in) n := by linarith only [hw, h2le]
    _ ≤ overheadTwo 2 n * overheadTwo (widthBudgetConst C_in) n :=
        mul_le_mul_of_nonneg_right h2o (overheadTwo_pos _ _).le
    _ = overheadTwo (widthBudgetConst C_in + 2) n := by rw [overheadTwo_mul]; congr 1; ring

theorem kiltzBox_inner_space_le_overhead {n : ℕ} (hn : 16 ≤ n) {C_in : ℝ} {S : KiltzBoxSpec}
    {p e m : ℕ} {fRem : List ℕ} {bases : List BaseTermData} {totalExpBound : ℕ}
    (B : KiltzBoxInputBudget n C_in S p e m fRem bases totalExpBound) :
    (innerSpace (buildKiltzNodeInput S p e m fRem bases totalExpBound) : ℝ) ≤
      overheadTwo (innerSpaceConst C_in) n := by
  set inp := buildKiltzNodeInput S p e m fRem bases totalExpBound
  have hV : inp.Valid := (kiltzBox_valid_and_psl hn B).1
  have hK := Classical.choose_spec innerSpace_poly inp hV
  set K_sp := Classical.choose innerSpace_poly
  have h1 : (innerSpace inp : ℝ) ≤ (((encode inp).width : ℝ) + 2) ^ K_sp := by
    have h0 : (innerSpace inp : ℝ) ≤ (((encode inp).width + 2 : ℕ) : ℝ) ^ K_sp := by exact_mod_cast hK
    simpa only [Nat.cast_add, Nat.cast_ofNat] using h0
  have hW2 := width_add_two_le_overhead hn B
  calc (innerSpace inp : ℝ)
      ≤ (overheadTwo (widthBudgetConst C_in + 2) n) ^ K_sp :=
        h1.trans (pow_le_pow_left₀ (by positivity) hW2 K_sp)
    _ = overheadTwo (innerSpaceConst C_in) n := by
        rw [overheadTwo_pow]; rfl

theorem kiltzBox_inner_time_le_nodeTimeTwo {n : ℕ} (hn : 16 ≤ n) {C_in : ℝ} {S : KiltzBoxSpec}
    {p e m : ℕ} {fRem : List ℕ} {bases : List BaseTermData} {totalExpBound : ℕ}
    (B : KiltzBoxInputBudget n C_in S p e m fRem bases totalExpBound) :
    (innerTime (buildKiltzNodeInput S p e m fRem bases totalExpBound) : ℝ) ≤
      overheadTwo (innerTimeConst C_in) n * nodeTimeTwo n := by
  set inp := buildKiltzNodeInput S p e m fRem bases totalExpBound
  have hV : inp.Valid := (kiltzBox_valid_and_psl hn B).1
  have hK := Classical.choose_spec innerTime_bound inp hV
  set K_tm := Classical.choose innerTime_bound
  have h1 : (innerTime inp : ℝ) ≤
      (((encode inp).width : ℝ) + 2) ^ K_tm *
        (((innerFreqRadices inp).prod : ℝ) * ((jwScaleRadices inp).prod : ℝ)) := by
    have h0 : (innerTime inp : ℝ) ≤
        ((((encode inp).width + 2) ^ K_tm * (innerFreqRadices inp).prod * (jwScaleRadices inp).prod : ℕ) : ℝ) := by
      exact_mod_cast hK
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, mul_assoc] using h0
  have hW_pow : (((encode inp).width : ℝ) + 2) ^ K_tm ≤
      overheadTwo ((widthBudgetConst C_in + 2) * (K_tm : ℝ)) n := by
    calc _ ≤ (overheadTwo (widthBudgetConst C_in + 2) n) ^ K_tm :=
          pow_le_pow_left₀ (by positivity) (width_add_two_le_overhead hn B) K_tm
      _ = overheadTwo ((widthBudgetConst C_in + 2) * (K_tm : ℝ)) n := overheadTwo_pow _ _ _
  have hfreq : ((innerFreqRadices inp).prod : ℝ) ≤ overheadTwo (C_in + 230) n * (YTwo n : ℝ) ^ 2 := by
    have hf := kiltz_freq_prod_le_overhead_Y2 hn S (p ^ e) B.hd B.hg B.hA B.hV_ov
    exact hf
  have hjw : ((jwScaleRadices inp).prod : ℝ) ≤
      overheadTwo (4 * logb 2 (4 * (budgetLogConst C_in : ℝ) + 60) + 16) n * (n : ℝ) ^ ((dTwo n : ℝ) / 2) :=
    (kiltzBox_jw_and_pad hn B).1
  have hloops := kiltz_inner_loops_le hfreq hjw (Nat.cast_nonneg _)
  calc (innerTime inp : ℝ)
      ≤ overheadTwo ((widthBudgetConst C_in + 2) * (K_tm : ℝ)) n *
          (((innerFreqRadices inp).prod : ℝ) * ((jwScaleRadices inp).prod : ℝ)) :=
        h1.trans (mul_le_mul_of_nonneg_right hW_pow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    _ ≤ overheadTwo ((widthBudgetConst C_in + 2) * (K_tm : ℝ)) n *
          (overheadTwo ((C_in + 230) + (4 * logb 2 (4 * (budgetLogConst C_in : ℝ) + 60) + 16)) n * nodeTimeTwo n) :=
        mul_le_mul_of_nonneg_left hloops (overheadTwo_pos _ _).le
    _ = overheadTwo (innerTimeConst C_in) n * nodeTimeTwo n := by
        rw [← mul_assoc, overheadTwo_mul]; congr 2; unfold innerTimeConst; dsimp only [K_tm]; ring

/-- Single-box two-zone system wrapping `Sqrt12.InnerMachine.innerMachine`. -/
noncomputable def kiltzSingleBoxSystem : TwoZone.System :=
  (TwoZoneProg.callInnerTree (inner := innerMachine)).toSystem

noncomputable def singleBoxTM0Steps (inp : NodeInput) : ℕ :=
  compiledTime (22 * innerSpace inp + 13) (14 * innerSpace inp + 8) 1 (innerTime inp) (2 * innerSpace inp)

theorem kiltzSingleBoxSystem_runs {inp : NodeInput} (hV : inp.Valid) :
    kiltzSingleBoxSystem.Runs (encode inp).bits (encode (nodeTargetRem inp)).bits
      (22 * innerSpace inp + 13) (14 * innerSpace inp + 8) 1 (innerTime inp) (2 * innerSpace inp) := by
  have hrun := innerMachine_runs hV
  have hw_in : (encode inp).width ≤ innerSpace inp := by
    have h := spaceRuns_width_start hrun
    simp only [width_io_two, List.length_nil, Tree.bits_length] at h; omega
  have hw_out : (encode (nodeTargetRem inp)).bits.length ≤ innerSpace inp := by
    have h := spaceRuns_width_end hrun
    simp only [width_io_two, List.length_nil] at h; omega
  have hcall := TwoZoneProg.callInnerTree_runs (s := []) (u := []) hrun
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hcall
  exact TwoZoneProg.toSystem_runs (hcall.mono (by omega) le_rfl (by omega) (by omega) le_rfl)

private lemma compiledTime_singleBox_le {n sp tm : ℕ} {C_S C_T : ℝ} (hn : 16 ≤ n)
    (hS_nn : 0 ≤ C_S) (hT_nn : 0 ≤ C_T)
    (hSp : (sp : ℝ) ≤ overheadTwo C_S n)
    (hTm : (tm : ℝ) ≤ overheadTwo C_T n * nodeTimeTwo n) :
    (compiledTime (22 * sp + 13) (14 * sp + 8) 1 tm (2 * sp) : ℝ) ≤
      overheadTwo (C_T + 2 * C_S + 20) n * nodeTimeTwo n := by
  have h1S : (1 : ℝ) ≤ overheadTwo C_S n := one_le_overheadTwo hS_nn
  have hnode1 : (1 : ℝ) ≤ nodeTimeTwo n := by
    unfold nodeTimeTwo
    have hY1 : (1 : ℝ) ≤ (YTwo n : ℝ) := by exact_mod_cast YTwo_pos n
    exact one_le_mul_of_one_le_of_one_le (by nlinarith only [hY1])
      (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity))
  have h1T : (1 : ℝ) ≤ overheadTwo C_T n * nodeTimeTwo n :=
    one_le_mul_of_one_le_of_one_le (one_le_overheadTwo hT_nn) hnode1
  have h20 : (30000 : ℝ) ≤ overheadTwo 20 n := by
    have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
    have h1 : (30000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ) := by norm_num
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsq4]))
  have hraw : (compiledTime (22 * sp + 13) (14 * sp + 8) 1 tm (2 * sp) : ℝ) ≤
      30000 * ((overheadTwo C_T n * nodeTimeTwo n) * (overheadTwo C_S n) ^ 2) := by
    unfold compiledTime; push_cast
    set S_r : ℝ := (sp : ℝ)
    set T_r : ℝ := (tm : ℝ)
    set Os : ℝ := overheadTwo C_S n
    set Ot : ℝ := overheadTwo C_T n * nodeTimeTwo n
    have hS0 : 0 ≤ S_r := Nat.cast_nonneg _
    have hT0 : 0 ≤ T_r := Nat.cast_nonneg _
    have hOs2 : Os ≤ Os ^ 2 := by nlinarith only [h1S]
    have h1 : (22 * S_r + 13 + 1 + 1) * (1 + (14 * S_r + 8) + 2 * S_r) ≤ 1000 * Os ^ 2 := by nlinarith only [hSp, h1S, hS0]
    have h2 : (T_r + 1) * (1 + 2 * S_r) ≤ 6 * (Ot * Os) := by nlinarith only [hTm, hSp, h1S, h1T, hS0, hT0]
    have h3 : 1000 * Os ^ 2 ≤ 1000 * (Ot * Os ^ 2) := by nlinarith only [h1T, sq_nonneg Os]
    have h4 : 6 * (Ot * Os) ≤ 6 * (Ot * Os ^ 2) := by nlinarith only [hOs2, h1T]
    have hnn_t : 0 ≤ Ot * Os ^ 2 := mul_nonneg (by linarith only [h1T]) (sq_nonneg _)
    rw [one_mul]; linarith only [h1, h2, h3, h4, hnn_t]
  have hpow2 : (overheadTwo C_S n) ^ 2 = overheadTwo (2 * C_S) n := by
    rw [overheadTwo_pow]; congr 1; push_cast; ring
  calc (compiledTime (22 * sp + 13) (14 * sp + 8) 1 tm (2 * sp) : ℝ)
      ≤ 30000 * (overheadTwo C_T n * overheadTwo (2 * C_S) n * nodeTimeTwo n) := by
        rw [← hpow2]; linarith only [hraw]
    _ ≤ overheadTwo 20 n * (overheadTwo (C_T + 2 * C_S) n * nodeTimeTwo n) := by
        rw [overheadTwo_mul]
        exact mul_le_mul_of_nonneg_right h20 (mul_nonneg (overheadTwo_pos _ _).le (by linarith only [hnode1]))
    _ = overheadTwo (C_T + 2 * C_S + 20) n * nodeTimeTwo n := by
        rw [← mul_assoc, overheadTwo_mul]; congr 2; ring

/-- **Deliverable 2 Master Theorem (`kiltzBox_inner_halts_correct`):**
There exists a single fixed numbered single-tape Turing machine `M : TM0.Machine (Fin (a+3)) (Fin (s+1))`
such that for EVERY `n ≥ 16` and EVERY Kiltz box input satisfying `KiltzBoxInputBudget`:
1. `Sqrt12.InnerMachine.innerMachine` halts on `encode inp` in `≤ innerTime inp` steps and `≤ innerSpace inp` bits
   with exact output `encode (nodeTargetRem inp)`,
2. `M` halts on `(encode inp).bits` with exact output `(encode (nodeTargetRem inp)).bits`
   in `singleBoxTM0Steps inp` single-tape `TM0` steps,
3. `(innerSpace inp : ℝ) ≤ overheadTwo (innerSpaceConst C_in) n`,
4. `(singleBoxTM0Steps inp : ℝ) ≤ overheadTwo (innerTM0TimeConst C_in) n * nodeTimeTwo n`. -/
theorem kiltzBox_inner_halts_correct :
    ∃ a s : ℕ, ∃ M : Turing.TM0.Machine (Fin (a + 3)) (Fin (s + 1)),
      ∀ {n : ℕ} (_hn : 16 ≤ n) {C_in : ℝ} {S : KiltzBoxSpec} {p e m : ℕ}
        {fRem : List ℕ} {bases : List BaseTermData} {totalExpBound : ℕ}
        (_B : KiltzBoxInputBudget n C_in S p e m fRem bases totalExpBound),
        let inp := buildKiltzNodeInput S p e m fRem bases totalExpBound
        SpaceRuns innerMachine (io (encode inp).bits []) (io (encode (nodeTargetRem inp)).bits [])
          (innerTime inp) (innerSpace inp) ∧
        ECSolve.Specification.halts M (encode inp).bits (encode (nodeTargetRem inp)).bits
          (singleBoxTM0Steps inp) ∧
        (innerSpace inp : ℝ) ≤ overheadTwo (innerSpaceConst C_in) n ∧
        (singleBoxTM0Steps inp : ℝ) ≤ overheadTwo (innerTM0TimeConst C_in) n * nodeTimeTwo n := by
  obtain ⟨a, s, M, hcomp⟩ := TwoZone.compile kiltzSingleBoxSystem
  refine ⟨a, s, M, fun {n} hn {C_in} {S} {p e m} {fRem} {bases} {totalExpBound} B => ?_⟩
  intro inp0
  have hV : inp0.Valid := (kiltzBox_valid_and_psl hn B).1
  have hSp : (innerSpace inp0 : ℝ) ≤ overheadTwo (innerSpaceConst C_in) n :=
    kiltzBox_inner_space_le_overhead hn B
  have hTm : (innerTime inp0 : ℝ) ≤ overheadTwo (innerTimeConst C_in) n * nodeTimeTwo n :=
    kiltzBox_inner_time_le_nodeTimeTwo hn B
  generalize heq : inp0 = inp at hV hSp hTm ⊢
  clear heq
  have hhalts := hcomp (kiltzSingleBoxSystem_runs hV)
  refine ⟨innerMachine_runs hV, hhalts, hSp, ?_⟩
  have hSp_nn : 0 ≤ innerSpaceConst C_in := by
    unfold innerSpaceConst widthBudgetConst
    exact mul_nonneg (by linarith only [B.hC, Nat.cast_nonneg (α := ℝ) (2 * budgetLogConst C_in + 90)]) (Nat.cast_nonneg _)
  have hTm_nn : 0 ≤ innerTimeConst C_in := by
    unfold innerTimeConst widthBudgetConst
    have hK_pos : (1 : ℝ) ≤ 4 * (budgetLogConst C_in : ℝ) + 60 := by linarith only [Nat.cast_nonneg (α := ℝ) (budgetLogConst C_in)]
    have hlog_nn : 0 ≤ logb 2 (4 * (budgetLogConst C_in : ℝ) + 60) := Real.logb_nonneg (by norm_num) hK_pos
    have hw_nn : 0 ≤ (4 * C_in + 3820 + 256 * ((2 * budgetLogConst C_in + 90 : ℕ) : ℝ) + 2) *
        ((Classical.choose innerTime_bound : ℕ) : ℝ) :=
      mul_nonneg (by linarith only [B.hC, Nat.cast_nonneg (α := ℝ) (2 * budgetLogConst C_in + 90)]) (Nat.cast_nonneg _)
    linarith only [hw_nn, B.hC, hlog_nn]
  exact compiledTime_singleBox_le hn hSp_nn hTm_nn hSp hTm

end LHalf2.ExactSumTM
