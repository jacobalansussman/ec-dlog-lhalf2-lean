import LHalf2.ExactSumTM_P1

/-!
# Multi-Box Partition & Exact Polynomial Sum Identity (`ExactSumTM_P2`)

Helper module for `LHalf2.ExactSumTM`:
1. `boxSpecOfPos` / `nonemptyBoxes`: decomposes `[0, ℓ)` (`ℓ ≤ YTwo n ^ dTwo n`) into `≤ dTwo n`
   nonempty radix-`Y` boxes, each satisfying `KiltzBoxInputBudget`.
2. `kiltz_boxes_sum_eq_totalDen_mul`: summing the `≤ dTwo n` polynomial outputs
   `nodeTargetRem` mod `p^e` equals `(totalDen (ATwo n) (dTwo n) (gTwo n)) * ∑_{j < ℓ} ∏ b_λ^{Q_λ(j)}`.
-/

namespace LHalf2.ExactSumTM

open Finset BigOperators Real
open ECSolve.TraceCRT.BinaryPT
open ECIdentity.Rate
open Sqrt12.PTKit Sqrt12.NodeTypes Sqrt12.PadicLift Sqrt12.InnerMachine
open LHalf2.RateTwo LHalf2.BoxPartition LHalf2.SingleLevelLayout

noncomputable section

def boxLo (n ℓ : ℕ) (pos i : Fin (dTwo n)) : ℤ :=
  if pos < i then (digit (YTwo n) i.val ℓ : ℤ) else 0

def boxHi (n ℓ : ℕ) (pos i : Fin (dTwo n)) : ℤ :=
  if pos < i then (digit (YTwo n) i.val ℓ : ℤ) + 1
  else if i = pos then (boxBound (YTwo n) (dTwo n) ℓ pos : ℤ)
  else (YTwo n : ℤ)

def boxSpecOfPos (n ℓ : ℕ) (pos : Fin (dTwo n)) : KiltzBoxSpec where
  d := dTwo n
  g := gTwo n
  A := ATwo n
  V_top := dTwo n * topRadius (ATwo n) (dTwo n) ^ 2
  lo := boxLo n ℓ pos
  hi := boxHi n ℓ pos

def nonemptyBoxes (n ℓ : ℕ) : List (Fin (dTwo n)) :=
  (List.finRange (dTwo n)).filter fun pos => decide (0 < boxBound (YTwo n) (dTwo n) ℓ pos)

theorem nonemptyBoxes_length_le (n ℓ : ℕ) : (nonemptyBoxes n ℓ).length ≤ dTwo n := by
  unfold nonemptyBoxes
  exact (List.length_filter_le _ _).trans (by simp)

def boxInputOfPos (n ℓ p e m : ℕ) (fRem : List ℕ) (bases : List BaseTermData)
    (totalExpBound : ℕ) (pos : Fin (dTwo n)) : NodeInput :=
  buildKiltzNodeInput (boxSpecOfPos n ℓ pos) p e m fRem bases totalExpBound

def boxInputs (n ℓ p e m : ℕ) (fRem : List ℕ) (bases : List BaseTermData)
    (totalExpBound : ℕ) : List NodeInput :=
  (nonemptyBoxes n ℓ).map (boxInputOfPos n ℓ p e m fRem bases totalExpBound)

noncomputable def sumBoxOutputs (M₀ m : ℕ) (inps : List NodeInput) : List ℕ :=
  inps.foldl (fun acc inp => rAdd M₀ acc (nodeTargetRem inp)) (List.replicate m 0)

noncomputable def totalBoxTM0Steps (n ℓ p e m : ℕ) (fRem : List ℕ) (bases : List BaseTermData)
    (totalExpBound : ℕ) : ℕ :=
  ((boxInputs n ℓ p e m fRem bases totalExpBound).map singleBoxTM0Steps).sum

noncomputable def peakBoxSpace (n ℓ p e m : ℕ) (fRem : List ℕ) (bases : List BaseTermData)
    (totalExpBound : ℕ) : ℕ :=
  ((boxInputs n ℓ p e m fRem bases totalExpBound).map innerSpace).foldl max 0

/-- Uniform `D^* = overheadTwo C_in n` input budget for an entire `[0, ℓ)` interval sum. -/
structure KiltzIntervalBudget (n ℓ : ℕ) (C_in : ℝ) (p e m : ℕ) (fRem : List ℕ)
    (bases : List BaseTermData) (totalExpBound : ℕ) : Prop where
  hC : 15 ≤ C_in
  hℓ : ℓ ≤ YTwo n ^ dTwo n
  hp : p.Prime
  he : 1 ≤ e
  hm : 1 ≤ m
  hf_len : fRem.length = m
  hf_lt : ∀ x ∈ fRem, x < p ^ e
  hm_ov : (m : ℝ) ≤ overheadTwo C_in n
  hM0_sz : ((max (p ^ e) 1).size : ℝ) ≤ overheadTwo C_in n
  hb_len : ∀ b ∈ bases, b.poly.length ≤ m
  hb_lt : ∀ b ∈ bases, ∀ c ∈ b.poly, c < p ^ e
  hb_count : (bases.length : ℝ) ≤ overheadTwo C_in n
  hb_exp_w : ∀ b ∈ bases, ((encode b.exp).width : ℝ) ≤ overheadTwo C_in n
  hteb_ov : (totalExpBound : ℝ) ≤ overheadTwo C_in n
  hb_pos : ∀ pos : Fin (dTwo n), ∀ z : Fin (boxSpecOfPos n ℓ pos).dim → ℤ,
    (boxInputOfPos n ℓ p e m fRem bases totalExpBound pos).inQuadRegion z →
    ∀ b ∈ bases, 1 ≤ b.exp.evalZ (boxSpecOfPos n ℓ pos).dim z
  hb_sum : ∀ pos : Fin (dTwo n), ∀ z : Fin (boxSpecOfPos n ℓ pos).dim → ℤ,
    (boxInputOfPos n ℓ p e m fRem bases totalExpBound pos).inQuadRegion z →
    (bases.map fun b => (b.exp.evalZ (boxSpecOfPos n ℓ pos).dim z).toNat).sum ≤ totalExpBound

theorem KiltzIntervalBudget.boxBudget {n ℓ p e m : ℕ} {C_in : ℝ} {fRem : List ℕ}
    {bases : List BaseTermData} {totalExpBound : ℕ} (hn : 16 ≤ n)
    (B : KiltzIntervalBudget n ℓ C_in p e m fRem bases totalExpBound)
    {pos : Fin (dTwo n)} (hpos : 0 < boxBound (YTwo n) (dTwo n) ℓ pos) :
    KiltzBoxInputBudget n C_in (boxSpecOfPos n ℓ pos) p e m fRem bases totalExpBound := by
  have hYp : 0 < YTwo n := YTwo_pos n
  have hbb_le : boxBound (YTwo n) (dTwo n) ℓ pos ≤ YTwo n := by
    unfold boxBound
    split_ifs with h
    · have hpow : YTwo n ^ dTwo n = YTwo n ^ pos.val * YTwo n := by rw [← pow_succ, h]
      exact Nat.div_le_of_le_mul (hpow ▸ B.hℓ)
    · exact (Nat.mod_lt _ hYp).le
  refine
    { hC := by linarith only [B.hC], hd := rfl, hg := rfl, hA := rfl,
      hV_ov := (topBall_cutoff_le_overhead (by omega)).trans (overheadTwo_mono B.hC),
      hlo_lt := fun i => by simp only [boxSpecOfPos, boxLo, boxHi]; split_ifs <;> omega,
      hlo_abs := fun i => by
        simp only [boxSpecOfPos, boxLo]; split_ifs
        · rw [Int.natAbs_natCast]; exact (Nat.mod_lt _ hYp).le
        · simp,
      hlen_le := fun i => by simp only [boxSpecOfPos, boxLo, boxHi]; split_ifs <;> omega,
      hp := B.hp, he := B.he, hm := B.hm, hf_len := B.hf_len, hf_lt := B.hf_lt,
      hm_ov := B.hm_ov, hM0_sz := B.hM0_sz, hb_len := B.hb_len, hb_lt := B.hb_lt,
      hb_count := B.hb_count, hb_exp_w := B.hb_exp_w, hteb_ov := B.hteb_ov,
      hb_pos := B.hb_pos pos, hb_sum := B.hb_sum pos }

private lemma inBox_iff_boxLo_boxHi (n ℓ : ℕ) (pos : Fin (dTwo n))
    (w : KiltzTuple ℤ (dTwo n) (gTwo n)) :
    inBox (ATwo n) (dTwo n) (gTwo n) ℓ pos w ↔
      ∀ i : Fin (dTwo n), boxLo n ℓ pos i ≤ fullDigit (ATwo n) w.1 w.2 i ∧
        fullDigit (ATwo n) w.1 w.2 i < boxHi n ℓ pos i := by
  refine forall_congr' fun i => ?_
  have hYeq : (ATwo n ^ 2 + 1) ^ gTwo n = YTwo n := rfl
  simp only [boxInterval, boxLo, boxHi, hYeq]
  split_ifs with h1 h2
  · simp only [Finset.mem_singleton]; omega
  · simp only [Finset.mem_range]; omega
  · simp only [Finset.mem_range]; omega

private lemma listToPolyZMod_rAdd (M₀ m : ℕ) (a b : List ℕ) (ha : a.length = m) (hb : b.length = m) :
    listToPolyZMod M₀ (rAdd M₀ a b) = listToPolyZMod M₀ a + listToPolyZMod M₀ b := by
  subst ha
  unfold listToPolyZMod rAdd
  rw [List.length_ofFn, hb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < (List.ofFn fun i : Fin a.length => (a.getD i.val 0 + b.getD i.val 0) % M₀).length := by
    rw [List.length_ofFn]; exact Finset.mem_range.mp hj
  have hget : (List.ofFn fun i : Fin a.length => (a.getD i.val 0 + b.getD i.val 0) % M₀).getD j 0 =
      (a.getD j 0 + b.getD j 0) % M₀ := by
    rw [List.getD_eq_getElem _ _ hj', List.getElem_ofFn]
  rw [← map_add]; congr 1
  rw [← Nat.cast_add]
  exact (congrArg (Nat.cast : ℕ → ZMod M₀) hget).trans (ZMod.natCast_mod _ _)

private lemma listToPolyZMod_replicate_zero (M₀ m : ℕ) :
    listToPolyZMod M₀ (List.replicate m 0) = 0 := by
  unfold listToPolyZMod
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [List.length_replicate] at hj
  rw [List.getD_eq_getElem _ _ (by simp [Finset.mem_range.mp hj]), List.getElem_replicate]
  simp

/-- **Exact Multi-Box Sum Theorem (`kiltz_boxes_sum_eq_totalDen_mul`):**
Evaluating all `≤ dTwo n` nonempty boxes of `[0, ℓ)` via `nodeTargetRem` and summing mod `p^e`
equals `(totalDen (ATwo n) (dTwo n) (gTwo n)) * ∑_{j < ℓ} ∏_{b ∈ bases} b.poly ^ Q(b, j)`. -/
theorem kiltz_boxes_sum_eq_totalDen_mul {n ℓ p e m : ℕ} {C_in : ℝ} {fRem : List ℕ}
    {bases : List BaseTermData} {totalExpBound : ℕ} (hn : 16 ≤ n)
    (B : KiltzIntervalBudget n ℓ C_in p e m fRem bases totalExpBound)
    (Q : BaseTermData → ℕ → ℕ)
    (hQ : ∀ pos : Fin (dTwo n), ∀ w ∈ validTuples (ATwo n) (dTwo n) (gTwo n), ∀ b ∈ bases,
      (b.exp.evalZ (boxSpecOfPos n ℓ pos).dim ((boxSpecOfPos n ℓ pos).toVec w)).toNat =
        Q b (tupleIndex (ATwo n) w)) :
    let M₀ := p ^ ((e - 1) + 1)
    let fLift : Polynomial (ZMod M₀) := fLiftPoly M₀ fRem
    let toR (cs : List ℕ) : LiftedRing p (e - 1) fLift :=
      AdjoinRoot.mk fLift (listToPolyZMod M₀ cs)
    toR (sumBoxOutputs (p ^ e) m (boxInputs n ℓ p e m fRem bases totalExpBound)) =
      (totalDen (ATwo n) (dTwo n) (gTwo n) : LiftedRing p (e - 1) fLift) *
        ∑ j ∈ Finset.range ℓ, (bases.map fun b => (toR b.poly) ^ Q b j).prod := by
  classical
  intro M₀ fLift toR
  have hM0_eq : p ^ e = M₀ := by dsimp only [M₀]; congr 1; have := B.he; omega
  have hfold : ∀ (l : List NodeInput) (acc : List ℕ),
      acc.length = m → (∀ inp ∈ l, inp.Valid ∧ inp.m = m) →
      toR (l.foldl (fun a inp => rAdd (p ^ e) a (nodeTargetRem inp)) acc) =
        toR acc + (l.map fun inp => toR (nodeTargetRem inp)).sum := by
    intro l; induction l with
    | nil => intro acc _ _; simp
    | cons inp rs ih =>
      intro acc hacc hvalid
      obtain ⟨hV, hm⟩ := hvalid inp List.mem_cons_self
      have hlen : (rAdd (p ^ e) acc (nodeTargetRem inp)).length = m := by simp [rAdd, hacc]
      have hrem_len : (nodeTargetRem inp).length = m := (nodeTargetRem_length hV).trans hm
      rw [List.foldl_cons, ih _ hlen (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))]
      have hadd : toR (rAdd (p ^ e) acc (nodeTargetRem inp)) = toR acc + toR (nodeTargetRem inp) := by
        dsimp only [toR]; rw [hM0_eq, listToPolyZMod_rAdd M₀ m _ _ hacc hrem_len, map_add]
      rw [hadd, List.map_cons, List.sum_cons, add_assoc]
  have hall_valid : ∀ inp ∈ boxInputs n ℓ p e m fRem bases totalExpBound, inp.Valid ∧ inp.m = m := by
    intro inp hinp; simp only [boxInputs, List.mem_map, nonemptyBoxes, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq] at hinp
    obtain ⟨pos, hpos, rfl⟩ := hinp
    exact ⟨(kiltzBox_valid_and_psl hn (B.boxBudget hn hpos)).1, rfl⟩
  have hsum_fold := hfold _ (List.replicate m 0) List.length_replicate hall_valid
  have hzero : toR (List.replicate m 0) = 0 := by
    dsimp only [toR]; rw [listToPolyZMod_replicate_zero, map_zero]
  change toR ((boxInputs n ℓ p e m fRem bases totalExpBound).foldl
    (fun acc inp => rAdd (p ^ e) acc (nodeTargetRem inp)) (List.replicate m 0)) = _
  rw [hsum_fold, hzero, zero_add, boxInputs, List.map_map]
  have hlist_sum :
      ((nonemptyBoxes n ℓ).map (fun pos => toR (nodeTargetRem (boxInputOfPos n ℓ p e m fRem bases totalExpBound pos)))).sum =
      ∑ pos : Fin (dTwo n),
        if 0 < boxBound (YTwo n) (dTwo n) ℓ pos then
          toR (nodeTargetRem (boxInputOfPos n ℓ p e m fRem bases totalExpBound pos))
        else 0 := by
    unfold nonemptyBoxes
    have hgen : ∀ (l : List (Fin (dTwo n))) (f : Fin (dTwo n) → LiftedRing p (e - 1) fLift),
        ((l.filter fun pos => decide (0 < boxBound (YTwo n) (dTwo n) ℓ pos)).map f).sum =
        (l.map fun pos => if 0 < boxBound (YTwo n) (dTwo n) ℓ pos then f pos else 0).sum := by
      intro l f; induction l with
      | nil => simp
      | cons a rs ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases h : 0 < boxBound (YTwo n) (dTwo n) ℓ a <;> simp [h, ih]
    rw [hgen, ← Fin.sum_univ_def]
  simp only [Function.comp_def]; rw [hlist_sum]
  have hterm : ∀ pos : Fin (dTwo n),
      (if 0 < boxBound (YTwo n) (dTwo n) ℓ pos then
        toR (nodeTargetRem (boxInputOfPos n ℓ p e m fRem bases totalExpBound pos))
      else 0) =
      ∑ w ∈ (validTuples (ATwo n) (dTwo n) (gTwo n)).filter (inBox (ATwo n) (dTwo n) (gTwo n) ℓ pos),
        (tupleWeight (ATwo n) (dTwo n) w.1 : LiftedRing p (e - 1) fLift) *
          (bases.map fun b => (toR b.poly) ^ Q b (tupleIndex (ATwo n) w)).prod := fun pos => by
    by_cases hpos : 0 < boxBound (YTwo n) (dTwo n) ℓ pos
    · rw [if_pos hpos]
      have hB := B.boxBudget hn hpos
      have hV := (kiltzBox_valid_and_psl hn hB).1
      have hbox : toR (nodeTargetRem (buildKiltzNodeInput (boxSpecOfPos n ℓ pos) p e m fRem bases totalExpBound)) =
          ∑ w ∈ validTuples (ATwo n) (dTwo n) (gTwo n),
            (tupleWeight (ATwo n) (dTwo n) w.1 : LiftedRing p (e - 1) fLift) *
              (if ∀ i : Fin (dTwo n), boxLo n ℓ pos i ≤ fullDigit (ATwo n) w.1 w.2 i ∧
                  fullDigit (ATwo n) w.1 w.2 i < boxHi n ℓ pos i then
                (bases.map fun b => (toR b.poly) ^ (b.exp.evalZ (boxSpecOfPos n ℓ pos).dim ((boxSpecOfPos n ℓ pos).toVec w)).toNat).prod
              else 0) :=
        kiltz_box_sum_eq_nodeTarget (boxSpecOfPos n ℓ pos) rfl hB.hlo_lt hV
      change toR (nodeTargetRem (buildKiltzNodeInput (boxSpecOfPos n ℓ pos) p e m fRem bases totalExpBound)) = _
      rw [hbox, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hiff := inBox_iff_boxLo_boxHi n ℓ pos w
      by_cases hin : inBox (ATwo n) (dTwo n) (gTwo n) ℓ pos w
      · rw [if_pos (hiff.mp hin), if_pos hin]; congr 1
        refine congrArg List.prod (List.map_congr_left fun b hb => ?_)
        rw [hQ pos w hw b hb]
      · rw [if_neg (mt hiff.mpr hin), if_neg hin, mul_zero]
    · rw [if_neg hpos]
      symm; refine Finset.sum_eq_zero fun w hw => ?_
      have hin := (Finset.mem_filter.mp hw).2 pos
      have hbb0 : boxBound ((ATwo n ^ 2 + 1) ^ gTwo n) (dTwo n) ℓ pos = 0 := by
        change boxBound (YTwo n) (dTwo n) ℓ pos = 0; omega
      simp [boxInterval, hbb0] at hin
  simp_rw [hterm]
  have hn1 : 1 < n := by omega
  exact redundant_expansion_sum
    (Nat.one_le_pow _ _ (by decide)) (tuning_two.dim_pos hn1)
    (Nat.ceil_pos.mpr (div_pos (aTwo_pos hn1) (by exact_mod_cast tuning_two.dim_pos hn1)))
    B.hℓ (fun j => (bases.map fun b => (toR b.poly) ^ Q b j).prod)

end

end LHalf2.ExactSumTM
