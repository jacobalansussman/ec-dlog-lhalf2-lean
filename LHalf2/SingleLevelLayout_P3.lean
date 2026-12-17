import LHalf2.SingleLevelLayout_P2
import LHalf2.RateTwo

/-!
# Kiltz Single-Level Layout: Exact Box Sum Recovery (`SingleLevelLayout_P3`)

Proves `kiltz_box_sum_eq_nodeTarget`: the output `nodeTargetRem (buildKiltzNodeInput ...)`
evaluated in `PadicLift.LiftedRing p (e - 1) fLift` equals the exact shell-weighted box sum
`∑ w ∈ validTuples S.A S.d S.g, tupleWeight S.A S.d w.1 * (if inBox then ∏ b^{Q(w)} else 0)`.
-/

namespace LHalf2.SingleLevelLayout

open Finset BigOperators Polynomial
open Sqrt12.NodeTypes Sqrt12.ModularShell Sqrt12.ShellWeightPT Sqrt12.PadicLift
open LHalf2.BoxPartition LHalf2.RateTwo

theorem overheadTwo_pos (C : ℝ) (n : ℕ) : 0 < overheadTwo C n := by
  unfold overheadTwo; positivity

theorem overheadTwo_mul (C₁ C₂ : ℝ) (n : ℕ) :
    overheadTwo C₁ n * overheadTwo C₂ n = overheadTwo (C₁ + C₂) n := by
  unfold overheadTwo; rw [← Real.rpow_add (by norm_num)]; congr 1; ring

theorem overheadTwo_pow (C : ℝ) (n k : ℕ) :
    (overheadTwo C n) ^ k = overheadTwo (C * (k : ℝ)) n := by
  unfold overheadTwo
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

theorem overheadTwo_mono {C₁ C₂ : ℝ} {n : ℕ} (h : C₁ ≤ C₂) :
    overheadTwo C₁ n ≤ overheadTwo C₂ n := by
  unfold overheadTwo
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))

theorem one_le_overheadTwo {C : ℝ} {n : ℕ} (hC : 0 ≤ C) : (1 : ℝ) ≤ overheadTwo C n := by
  unfold overheadTwo; exact Real.one_le_rpow (by norm_num) (mul_nonneg hC (Real.sqrt_nonneg _))

theorem two_le_overheadTwo {C : ℝ} {n : ℕ} (hC : 1 ≤ C) (hn : 1 ≤ n) :
    (2 : ℝ) ≤ overheadTwo C n := by
  unfold overheadTwo
  have hsq : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
    _ ≤ (2 : ℝ) ^ (C * √(n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hC, hsq])

theorem poly_le_overheadTwo {n : ℕ} (hn : 16 ≤ n) {x : ℝ} (hx : x ≤ 24 * (n : ℝ) ^ 2) :
    x ≤ overheadTwo 10 n := by
  have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have hnsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have harg : (0 : ℝ) ≤ 10 * √(n : ℝ) * Real.log 2 := by positivity
  have hexp5 := Real.sum_le_exp_of_nonneg harg 5
  simp [Finset.sum_range_succ, Nat.factorial] at hexp5
  have hlb : 6.9 * √(n : ℝ) ≤ 10 * √(n : ℝ) * Real.log 2 := by nlinarith only [hlog2, hsq4]
  have hpow4 : (6.9 * √(n : ℝ)) ^ 4 ≤ (10 * √(n : ℝ) * Real.log 2) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hlb 4
  have h24 : 24 * (n : ℝ) ^ 2 ≤ (6.9 * √(n : ℝ)) ^ 4 / 24 := by
    have heq : (6.9 * √(n : ℝ)) ^ 4 = (6.9 ^ 4) * (n : ℝ) ^ 2 := by
      calc (6.9 * √(n : ℝ)) ^ 4 = 6.9 ^ 4 * (√(n : ℝ) ^ 2) ^ 2 := by ring
        _ = 6.9 ^ 4 * (n : ℝ) ^ 2 := by rw [hnsq]
    rw [heq]; nlinarith only [sq_nonneg (n : ℝ)]
  have hrp : overheadTwo 10 n = Real.exp (10 * √(n : ℝ) * Real.log 2) := by
    unfold overheadTwo; rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
  have hnn2 : (0 : ℝ) ≤ (10 * √(n : ℝ) * Real.log 2) ^ 2 / 2 := by positivity
  have hnn3 : (0 : ℝ) ≤ (10 * √(n : ℝ) * Real.log 2) ^ 3 / 6 := by positivity
  rw [hrp]; linarith only [hx, h24, hpow4, hexp5, harg, hnn2, hnn3]

theorem kiltz_box_sum_eq_nodeTarget (S : KiltzBoxSpec)
    (hVtop : S.V_top = S.d * topRadius S.A S.d ^ 2)
    (hlo : ∀ i, S.lo i < S.hi i) {p e m : ℕ}
    {fRem : List ℕ} {bases : List BaseTermData} {totalExpBound : ℕ}
    (hV : (buildKiltzNodeInput S p e m fRem bases totalExpBound).Valid) :
    let M₀ := p ^ ((e - 1) + 1)
    let fLift : Polynomial (ZMod M₀) := fLiftPoly M₀ fRem
    let toR (cs : List ℕ) : LiftedRing p (e - 1) fLift :=
      AdjoinRoot.mk fLift (listToPolyZMod M₀ cs)
    toR (nodeTargetRem (buildKiltzNodeInput S p e m fRem bases totalExpBound)) =
      ∑ w ∈ validTuples S.A S.d S.g,
        (tupleWeight S.A S.d w.1 : LiftedRing p (e - 1) fLift) *
          (if ∀ i : Fin S.d, S.lo i ≤ fullDigit S.A w.1 w.2 i ∧ fullDigit S.A w.1 w.2 i < S.hi i then
            (bases.map fun b => (toR b.poly) ^ (b.exp.evalZ S.dim (S.toVec w)).toNat).prod
          else 0) := by
  classical
  intro M₀ fLift toR
  set inp := buildKiltzNodeInput S p e m fRem bases totalExpBound
  have he1 : 1 ≤ e := hV.e_pos
  have hM0_eq : p ^ e = M₀ := by dsimp only [M₀]; congr 1; omega
  let φ : Polynomial ℤ →+* LiftedRing p (e - 1) fLift :=
    (AdjoinRoot.mk fLift).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod M₀)))
  have hspec : toR (nodeTargetRem inp) = φ (nodeTargetPoly inp) := by
    simpa only [inp, buildKiltzNodeInput, buildKiltzNodeInputRaw, toR, φ, RingHom.comp_apply,
      Polynomial.coe_mapRingHom, fLift, M₀] using nodeTargetRem_spec hV
  rw [hspec, nodeTargetPoly, map_sum]
  have hquad_iff : ∀ w : KiltzTuple ℤ S.d S.g,
      inp.inQuadRegion (S.toVec w) ↔ w ∈ validTuples S.A S.d S.g := fun w => by
    simp only [inp, NodeInput.inQuadRegion, buildKiltzNodeInput, buildKiltzNodeInputRaw,
      KiltzBoxSpec.kiltzQuadTables, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton, validTuples, Finset.mem_product, levelBallPow, Fintype.mem_piFinset,
      mem_levelBall_iff, topBall, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro h
      refine ⟨fun ν => ?_, ?_, ?_⟩
      · have hν := (h (S.levelTable (p ^ e) ν) (Or.inl ⟨ν, rfl⟩)).2
        simp only [KiltzBoxSpec.levelTable, KiltzBoxSpec.levelQuadForm_evalZ,
          KiltzBoxSpec.toVec_vVar, KiltzBoxSpec.toVec_wVar, ← levelRadius_cast] at hν
        exact_mod_cast hν
      · intro i
        have ht := (h S.topBallTable (Or.inr rfl)).2
        simp only [KiltzBoxSpec.topBallTable, KiltzBoxSpec.topBallQuadForm_evalZ,
          KiltzBoxSpec.toVec_topVar, hVtop] at ht
        have hs := (Finset.single_le_sum (f := fun j : Fin S.d => w.2 j ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans ht
        have habs : |w.2 i| ≤ ((S.d * topRadius S.A S.d ^ 2 : ℕ) : ℤ) := by
          have : |w.2 i| * |w.2 i| = w.2 i ^ 2 := by rw [← sq, sq_abs]
          nlinarith [abs_nonneg (w.2 i)]
        exact abs_le.mp habs
      · simpa [KiltzBoxSpec.topBallTable, KiltzBoxSpec.topBallQuadForm_evalZ,
          KiltzBoxSpec.toVec_topVar, hVtop] using (h S.topBallTable (Or.inr rfl)).2
    · rintro ⟨hvw, _, htop⟩ t ht
      rcases ht with ⟨ν, rfl⟩ | rfl
      · simp only [KiltzBoxSpec.levelTable, KiltzBoxSpec.levelQuadForm_evalZ,
          KiltzBoxSpec.toVec_vVar, KiltzBoxSpec.toVec_wVar, ← levelRadius_cast]
        exact ⟨Int.natCast_nonneg _, by exact_mod_cast hvw ν⟩
      · simp only [KiltzBoxSpec.topBallTable, KiltzBoxSpec.topBallQuadForm_evalZ,
          KiltzBoxSpec.toVec_topVar, hVtop]
        exact ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, htop⟩
  have hwt_eq : ∀ w ∈ validTuples S.A S.d S.g,
      (((inp.quadTables.map fun t => t.weightAt (t.qForm.evalZ S.dim (S.toVec w))).prod : ℤ) :
        LiftedRing p (e - 1) fLift) = (tupleWeight S.A S.d w.1 : LiftedRing p (e - 1) fLift) := by
    intro w hw
    have hvw := Fintype.mem_piFinset.mp (Finset.mem_product.mp hw).1
    have htop := (Finset.mem_filter.mp (Finset.mem_product.mp hw).2).2
    have hcast_mod : ∀ a : ℤ, ((a % (p ^ e : ℕ) : ℤ) : LiftedRing p (e - 1) fLift) = (a : LiftedRing p (e - 1) fLift) := fun a => by
      have ha : a % ((p ^ e : ℕ) : ℤ) = a % (M₀ : ℤ) := by rw [hM0_eq]
      have hz : ((a % (M₀ : ℤ) : ℤ) : ZMod M₀) = (a : ZMod M₀) := by
        have hdiv := Int.emod_add_mul_ediv a (M₀ : ℤ)
        have hc := congrArg (Int.cast : ℤ → ZMod M₀) hdiv
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at hc
        exact hc
      have hmap : ∀ x : ℤ, (x : AdjoinRoot fLift) = AdjoinRoot.mk fLift (Polynomial.C (x : ZMod M₀)) := fun x => by simp
      change (a % ((p ^ e : ℕ) : ℤ) : AdjoinRoot fLift) = (a : AdjoinRoot fLift)
      rw [ha, hmap, hmap, hz]
    change (((inp.quadTables.map fun t => t.weightAt (t.qForm.evalZ S.dim (S.toVec w))).prod : ℤ) :
      AdjoinRoot fLift) = (tupleWeight S.A S.d w.1 : AdjoinRoot fLift)
    simp only [inp, buildKiltzNodeInput, buildKiltzNodeInputRaw, KiltzBoxSpec.kiltzQuadTables,
      List.map_append, List.map_map, List.map_singleton, List.prod_append, List.prod_singleton,
      Function.comp_def, Int.cast_mul]
    have htop_w : S.topBallTable.weightAt (S.topBallTable.qForm.evalZ S.dim (S.toVec w)) = 1 := by
      simp only [KiltzBoxSpec.topBallTable, QuadTableData.weightAt, KiltzBoxSpec.topBallQuadForm_evalZ,
        KiltzBoxSpec.toVec_topVar, hVtop]
      rw [if_pos ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, htop⟩]
      have hlt : (∑ i : Fin S.d, w.2 i ^ 2).toNat < (List.replicate (S.d * topRadius S.A S.d ^ 2 + 1) (1 : ℤ)).length := by
        rw [List.length_replicate]; omega
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_replicate]
    rw [htop_w, Int.cast_one, mul_one, ← Fin.prod_univ_def, tupleWeight, Int.cast_prod, Int.cast_prod]
    refine Finset.prod_congr rfl fun ν _ => ?_
    have hr := (mem_levelBall_iff S.A S.d (w.1 ν)).mp (hvw ν)
    simp only [KiltzBoxSpec.levelTable, QuadTableData.weightAt, KiltzBoxSpec.levelQuadForm_evalZ,
      KiltzBoxSpec.toVec_vVar, KiltzBoxSpec.toVec_wVar, ← levelRadius_cast, Int.toNat_natCast]
    rw [if_pos ⟨Int.natCast_nonneg _, by exact_mod_cast hr⟩]
    have hlt : levelRadius (w.1 ν) < ((computeShellWeights S.A S.d).2.map fun x => x % ((p ^ e : ℕ) : ℤ)).length := by
      rw [List.length_map, computeShellWeights_length]; omega
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, hcast_mod]
    unfold levelWeight
    have hlt2 : levelRadius (w.1 ν) < (computeShellWeights S.A S.d).2.length := by
      rw [computeShellWeights_length]; omega
    simp [hlt2]
  have hbase_eq : ∀ z : Fin S.dim → ℤ,
      φ ((bases.map fun b => b.toPolyZ ^ (b.exp.evalZ S.dim z).toNat).prod) =
        (bases.map fun b => (toR b.poly) ^ (b.exp.evalZ S.dim z).toNat).prod := fun z => by
    rw [map_list_prod, List.map_map]
    congr 1; refine List.map_congr_left fun b _ => ?_
    dsimp only [Function.comp_def]; rw [map_pow]; congr 1
    simp only [φ, toR, RingHom.comp_apply, Polynomial.coe_mapRingHom]
    congr 1; unfold BaseTermData.toPolyZ listToPolyZMod
    rw [Polynomial.map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.map_monomial]; simp
  have hfilt : ∑ z ∈ targetBox inp.dim inp.boundC, φ (nodeSummandPoly inp z) =
      ∑ z ∈ (targetBox inp.dim inp.boundC).filter inp.inQuadRegion, φ (nodeSummandPoly inp z) := by
    refine (Finset.sum_filter_of_ne fun z _ hne => ?_).symm
    by_contra hnot
    apply hne
    unfold NodeInput.inQuadRegion at hnot; push Not at hnot
    obtain ⟨t, ht, hbad⟩ := hnot
    have hwt0 : t.weightAt (t.qForm.evalZ inp.dim z) = 0 := by
      unfold QuadTableData.weightAt; rw [if_neg]; intro ⟨h0, hle⟩; exact absurd hle (not_le.mpr (hbad h0))
    have hp0 : (inp.quadTables.map fun t => t.weightAt (t.qForm.evalZ inp.dim z)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨t, ht, hwt0⟩)
    have h0 : nodeSummandPoly inp z = 0 := by unfold nodeSummandPoly; split_ifs <;> simp [hp0]
    rw [h0, map_zero]
  rw [hfilt]
  refine Finset.sum_bij (fun z _ => S.ofVec z) ?_ ?_ ?_ ?_
  · intro z hz
    have hq := (Finset.mem_filter.mp hz).2
    have heq : S.toVec (S.ofVec z) = z := S.tupleEquiv.right_inv z
    exact (hquad_iff (S.ofVec z)).mp (heq.symm ▸ hq)
  · intro z₁ _ z₂ _ hEq
    dsimp only at hEq
    have h1 : S.toVec (S.ofVec z₁) = z₁ := S.tupleEquiv.right_inv z₁
    have h2 : S.toVec (S.ofVec z₂) = z₂ := S.tupleEquiv.right_inv z₂
    rw [← h1, ← h2, hEq]
  · intro w hw
    have hq := (hquad_iff w).mpr hw
    exact ⟨S.toVec w, Finset.mem_filter.mpr ⟨(mem_targetBox_iff _ _ _).mpr (hV.quad_box _ hq), hq⟩,
      S.tupleEquiv.left_inv w⟩
  · intro z hz
    dsimp only
    have hto : S.toVec (S.ofVec z) = z := S.tupleEquiv.right_inv z
    have hw : S.ofVec z ∈ validTuples S.A S.d S.g :=
      (hquad_iff _).mp (hto.symm ▸ (Finset.mem_filter.mp hz).2)
    unfold nodeSummandPoly
    have hsign : inp.signZ z = 0 := by
      simp [NodeInput.signZ, inp, buildKiltzNodeInput, buildKiltzNodeInputRaw]
    have haff : (∀ iv ∈ inp.affIntervals, iv.holds inp.dim z) ↔
        ∀ i : Fin S.d, S.lo i ≤ fullDigit S.A (S.ofVec z).1 (S.ofVec z).2 i ∧
          fullDigit S.A (S.ofVec z).1 (S.ofVec z).2 i < S.hi i := by
      have h1 : (∀ iv ∈ S.kiltzAffIntervals, iv.holds S.dim z) ↔
          ∀ i : Fin S.d, S.lo i ≤ (S.rowAff i).evalZ S.dim z ∧ (S.rowAff i).evalZ S.dim z < S.hi i :=
        S.kiltzAffIntervals_holds_iff (fun i => (hlo i).le) z
      exact h1.trans (forall_congr' fun i => by
        have hrow : (S.rowAff i).evalZ S.dim z = fullDigit S.A (S.ofVec z).1 (S.ofVec z).2 i := by
          rw [← S.rowAff_evalZ_toVec, hto]
        rw [hrow])
    by_cases hcond : ∀ iv ∈ inp.affIntervals, iv.holds inp.dim z
    · rw [if_pos hcond, if_pos (haff.mp hcond), hsign, map_mul]
      have hC : ∀ c : ℤ, φ (Polynomial.C c) = (c : LiftedRing p (e - 1) fLift) := fun c => by simp [φ]
      rw [hC]; simp only [Int.zero_emod, ↓reduceIte, one_mul, hto]
      have hb' : φ ((inp.bases.map fun b => b.toPolyZ ^ (b.exp.evalZ inp.dim z).toNat).prod) =
          (bases.map fun b => (toR b.poly) ^ (b.exp.evalZ S.dim z).toNat).prod := hbase_eq z
      rw [hb']
      congr 1
      have hw' := hwt_eq (S.ofVec z) hw
      simpa only [hto] using hw'
    · rw [if_neg hcond, if_neg (mt haff.mpr hcond), map_zero, mul_zero]

end LHalf2.SingleLevelLayout
