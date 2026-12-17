import LHalf2.SingleLevelLayout_P1
import Sqrt12.NodeInputBridge

/-!
# Kiltz Single-Level Coercivity, `buildKiltzNodeInput`, & `Valid` (`SingleLevelLayout_P2`)

Proves diagonal coercivity (`PosDef`, Gaussian mass bound, `boundC` box containment),
constructs `buildKiltzNodeInput`, and proves `buildKiltzNodeInput_valid` (`NodeTypes.NodeInput.Valid`).
-/

namespace LHalf2.SingleLevelLayout

open Finset BigOperators Matrix Polynomial
open Sqrt12.NodeTypes Sqrt12.QuadFormBuild Sqrt12.ModularShell Sqrt12.ShellWeightPT
open Sqrt12.NodeInputBridge
open LHalf2.BoxPartition

namespace KiltzBoxSpec

def boundC (S : KiltzBoxSpec) : ℕ := max (shellCutoff S.A S.d) S.V_top
def maxCutoffPlusOne (S : KiltzBoxSpec) : ℕ := max (shellCutoff S.A S.d + 1) (S.V_top + 1)
def massBoundB (S : KiltzBoxSpec) : ℕ := (3 + 2 * S.maxCutoffPlusOne) ^ S.dim

theorem kiltzQuadTables_valid_basic (S : KiltzBoxSpec) {M₀ : ℕ} (hM : 1 ≤ M₀) :
    1 ≤ (S.kiltzQuadTables M₀).length ∧
    (∀ t ∈ S.kiltzQuadTables M₀, t.weights.length = t.cutoff + 1) ∧
    (∀ t ∈ S.kiltzQuadTables M₀, ∀ w ∈ t.weights, |w| ≤ (M₀ : ℤ)) ∧
    (∀ t ∈ S.kiltzQuadTables M₀, ∀ x : Fin S.dim → ℝ, 0 ≤ t.qForm.evalR S.dim x) := by
  refine ⟨by rw [S.kiltzQuadTables_length]; omega, ?_, ?_, ?_⟩
  · intro t ht
    simp only [kiltzQuadTables, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at ht
    rcases ht with ⟨ν, rfl⟩ | rfl
    · simp [levelTable, computeShellWeights_length]
    · simp [topBallTable]
  · intro t ht w hw
    simp only [kiltzQuadTables, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at ht
    rcases ht with ⟨ν, rfl⟩ | rfl
    · simp only [levelTable, List.mem_map] at hw
      obtain ⟨raw, _, rfl⟩ := hw
      have hM0 : (0 : ℤ) < (M₀ : ℤ) := by omega
      rw [abs_of_nonneg (Int.emod_nonneg raw hM0.ne')]
      exact (Int.emod_lt_of_pos raw hM0).le
    · simp only [topBallTable, List.mem_replicate] at hw
      rw [hw.2]; simp; omega
  · intro t ht x
    simp only [kiltzQuadTables, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at ht
    rcases ht with ⟨ν, rfl⟩ | rfl
    · simp only [levelTable, levelQuadForm_evalR]
      exact Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    · simp only [topBallTable, topBallQuadForm_evalR]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem inQuadRegion_boundC (S : KiltzBoxSpec) (M₀ : ℕ) (z : Fin S.dim → ℤ)
    (hq : ∀ t ∈ S.kiltzQuadTables M₀, 0 ≤ t.qForm.evalZ S.dim z ∧ t.qForm.evalZ S.dim z ≤ (t.cutoff : ℤ)) :
    ∀ k : Fin S.dim, |z k| ≤ (S.boundC : ℤ) := by
  have hsq : ∀ a : ℤ, a ^ 2 ≤ (S.boundC : ℤ) → |a| ≤ (S.boundC : ℤ) := fun a ha => by
    have : |a| * |a| = a ^ 2 := by rw [← sq, sq_abs]
    nlinarith [abs_nonneg a]
  have htop : ∑ i : Fin S.d, z (S.topVar i) ^ 2 ≤ (S.V_top : ℤ) := by
    simpa [topBallTable, topBallQuadForm_evalZ] using (hq S.topBallTable (by simp [kiltzQuadTables])).2
  have hlev : ∀ ν : Fin S.g, ∑ i : Fin S.d, (z (S.vVar ν i) ^ 2 + z (S.wVar ν i) ^ 2) ≤
      (shellCutoff S.A S.d : ℤ) := fun ν => by
    simpa [levelTable, levelQuadForm_evalZ] using (hq (S.levelTable M₀ ν) (by simp [kiltzQuadTables])).2
  have hV_le : (S.V_top : ℤ) ≤ (S.boundC : ℤ) := by
    unfold boundC; exact_mod_cast le_max_right (shellCutoff S.A S.d) S.V_top
  have hH_le : (shellCutoff S.A S.d : ℤ) ≤ (S.boundC : ℤ) := by
    unfold boundC; exact_mod_cast le_max_left (shellCutoff S.A S.d) S.V_top
  intro k
  have hk := S.dimEquiv.apply_symm_apply k
  cases h : S.dimEquiv.symm k with
  | inl i =>
    rw [h] at hk; rw [← hk]
    have hs := Finset.single_le_sum (f := fun j : Fin S.d => z (S.topVar j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact hsq _ (hs.trans (htop.trans hV_le))
  | inr p =>
    rcases p with ⟨ν, i, b⟩
    have hs := Finset.single_le_sum (f := fun j : Fin S.d => z (S.vVar ν j) ^ 2 + z (S.wVar ν j) ^ 2)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
    have hle : z (S.vVar ν i) ^ 2 + z (S.wVar ν i) ^ 2 ≤ (S.boundC : ℤ) :=
      hs.trans ((hlev ν).trans hH_le)
    cases b
    · rw [h] at hk; rw [← hk]; apply hsq
      change z (S.vVar ν i) ^ 2 ≤ (S.boundC : ℤ)
      linarith only [hle, sq_nonneg (z (S.wVar ν i))]
    · rw [h] at hk; rw [← hk]; apply hsq
      change z (S.wVar ν i) ^ 2 ≤ (S.boundC : ℤ)
      linarith only [hle, sq_nonneg (z (S.vVar ν i))]

theorem potentialR_lowerBound (S : KiltzBoxSpec) (M₀ : ℕ) (x : Fin S.dim → ℝ) :
    (1 / (S.maxCutoffPlusOne : ℝ)) * ∑ k : Fin S.dim, x k ^ 2 ≤
      ((S.kiltzQuadTables M₀).map fun t => t.qForm.evalR S.dim x / ((t.cutoff + 1 : ℕ) : ℝ)).sum := by
  have hm_pos : (0 : ℝ) < (S.maxCutoffPlusOne : ℝ) := by unfold maxCutoffPlusOne; positivity
  have hH_le : ((shellCutoff S.A S.d + 1 : ℕ) : ℝ) ≤ (S.maxCutoffPlusOne : ℝ) := by
    exact_mod_cast le_max_left (shellCutoff S.A S.d + 1) (S.V_top + 1)
  have hV_le : ((S.V_top + 1 : ℕ) : ℝ) ≤ (S.maxCutoffPlusOne : ℝ) := by
    exact_mod_cast le_max_right (shellCutoff S.A S.d + 1) (S.V_top + 1)
  simp only [kiltzQuadTables, List.map_append, List.map_map, List.map_singleton, List.sum_append,
    List.sum_singleton, Function.comp_def, levelTable, topBallTable, levelQuadForm_evalR,
    topBallQuadForm_evalR]
  rw [← Fin.sum_univ_def, S.sum_dim_eq (fun k => x k ^ 2), mul_add, add_comm]
  refine add_le_add ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left
      (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity) hH_le
  · rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity) hV_le

theorem mass_summable_and_bound (S : KiltzBoxSpec) (M₀ : ℕ) :
    let pot (x : Fin S.dim → ℝ) : ℝ :=
      ((S.kiltzQuadTables M₀).map fun t => t.qForm.evalR S.dim x / ((t.cutoff + 1 : ℕ) : ℝ)).sum
    Summable (fun z : Fin S.dim → ℤ => Real.exp (-Real.pi * pot (fun i => (z i : ℝ)) / 2)) ∧
    (∑' z : Fin S.dim → ℤ, Real.exp (-Real.pi * pot (fun i => (z i : ℝ)) / 2)) ≤ (S.massBoundB : ℝ) := by
  intro pot
  have hm_pos : (0 : ℝ) < (S.maxCutoffPlusOne : ℝ) := by unfold maxCutoffPlusOne; positivity
  have hc_pos : (0 : ℝ) < 1 / (S.maxCutoffPlusOne : ℝ) := by positivity
  have hpi : (1 : ℝ) ≤ Real.pi / 2 := by have := Real.pi_gt_three; linarith only [this]
  have hlb : ∀ z : Fin S.dim → ℤ,
      ∑ k : Fin S.dim, (1 / (S.maxCutoffPlusOne : ℝ)) * ((z k : ℝ) - 0) ^ 2 ≤
        Real.pi * pot (fun i => (z i : ℝ)) / 2 := fun z => by
    simp only [sub_zero, ← Finset.mul_sum]
    have hpot := S.potentialR_lowerBound M₀ (fun i => (z i : ℝ))
    have hnn : (0 : ℝ) ≤ (1 / (S.maxCutoffPlusOne : ℝ)) * ∑ k : Fin S.dim, (z k : ℝ) ^ 2 :=
      mul_nonneg hc_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1 := hpot.trans (le_mul_of_one_le_left (hnn.trans hpot) hpi)
    linarith only [h1]
  obtain ⟨hsum, hbd⟩ := tsum_exp_neg_multi_le hc_pos (fun _ => 0)
    (fun z => Real.pi * pot (fun i => (z i : ℝ)) / 2) hlb
  have heq : (fun z : Fin S.dim → ℤ => Real.exp (-(Real.pi * pot (fun i => (z i : ℝ)) / 2))) =
      fun z : Fin S.dim → ℤ => Real.exp (-Real.pi * pot (fun i => (z i : ℝ)) / 2) := by
    ext z; congr 1; ring
  rw [heq] at hsum hbd
  refine ⟨hsum, hbd.trans ?_⟩
  have hcast : (3 + 2 / (1 / (S.maxCutoffPlusOne : ℝ))) ^ S.dim = (S.massBoundB : ℝ) := by
    unfold massBoundB; rw [one_div, div_inv_eq_mul]; push_cast; rfl
  rw [hcast]

end KiltzBoxSpec

/-! ### `buildKiltzNodeInput` and `buildKiltzNodeInput_valid` -/

def buildKiltzNodeInputRaw (S : KiltzBoxSpec) (p e m : ℕ) (fRem : List ℕ)
    (bases : List BaseTermData) (totalExpBound : ℕ) : NodeInput :=
  let M₀ := p ^ e
  { p := p, e := e, M₀ := M₀, m := m, fRem := fRem, dim := S.dim, bases := bases,
    signConst := 0, signLin := [], quadTables := S.kiltzQuadTables M₀,
    affIntervals := S.kiltzAffIntervals, boundC := S.boundC,
    totalExpBound := totalExpBound, massBoundB := S.massBoundB, padLen := 0, pad := [] }

def buildKiltzNodeInput (S : KiltzBoxSpec) (p e m : ℕ) (fRem : List ℕ)
    (bases : List BaseTermData) (totalExpBound : ℕ) : NodeInput :=
  let raw := buildKiltzNodeInputRaw S p e m fRem bases totalExpBound
  let pLen := requiredPadLen raw
  { raw with padLen := pLen, pad := List.replicate pLen false }

theorem buildKiltzNodeInput_valid (S : KiltzBoxSpec) (hlo : ∀ i, S.lo i < S.hi i)
    {p e m : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hm : 1 ≤ m)
    {fRem : List ℕ} (hf_len : fRem.length = m) (hf_lt : ∀ x ∈ fRem, x < p ^ e)
    {bases : List BaseTermData} {totalExpBound : ℕ}
    (hb_len : ∀ b ∈ bases, b.poly.length ≤ m)
    (hb_lt : ∀ b ∈ bases, ∀ c ∈ b.poly, c < p ^ e)
    (hb_pos : ∀ z : Fin S.dim → ℤ,
      (buildKiltzNodeInput S p e m fRem bases totalExpBound).inQuadRegion z →
      ∀ b ∈ bases, 1 ≤ b.exp.evalZ S.dim z)
    (hb_sum : ∀ z : Fin S.dim → ℤ,
      (buildKiltzNodeInput S p e m fRem bases totalExpBound).inQuadRegion z →
      (bases.map fun b => (b.exp.evalZ S.dim z).toNat).sum ≤ totalExpBound) :
    (buildKiltzNodeInput S p e m fRem bases totalExpBound).Valid := by
  set M₀ := p ^ e
  have hM1 : 1 ≤ M₀ := Nat.one_le_pow _ _ hp.pos
  obtain ⟨ht_ne, ht_len, ht_bd, ht_nn⟩ := S.kiltzQuadTables_valid_basic hM1
  set inp := buildKiltzNodeInput S p e m fRem bases totalExpBound
  have hpot_even : ∀ x : Fin S.dim → ℝ, inp.potentialR (-x) = inp.potentialR x := fun x => by
    unfold NodeInput.potentialR
    simp only [inp, buildKiltzNodeInput, buildKiltzNodeInputRaw, KiltzBoxSpec.kiltzQuadTables,
      List.map_append, List.map_map, List.map_singleton, List.sum_append, List.sum_singleton,
      Function.comp_def, KiltzBoxSpec.levelTable, KiltzBoxSpec.topBallTable,
      KiltzBoxSpec.levelQuadForm_evalR, KiltzBoxSpec.topBallQuadForm_evalR, Pi.neg_apply, neg_sq]
  have hpot_zero : inp.potentialR (0 : Fin S.dim → ℝ) = 0 := by
    unfold NodeInput.potentialR
    simp only [inp, buildKiltzNodeInput, buildKiltzNodeInputRaw, KiltzBoxSpec.kiltzQuadTables,
      List.map_append, List.map_map, List.map_singleton, List.sum_append, List.sum_singleton,
      Function.comp_def, KiltzBoxSpec.levelTable, KiltzBoxSpec.topBallTable,
      KiltzBoxSpec.levelQuadForm_evalR, KiltzBoxSpec.topBallQuadForm_evalR, Pi.zero_apply]
    simp
  have hc_pos : (0 : ℝ) < 1 / (S.maxCutoffPlusOne : ℝ) := by unfold KiltzBoxSpec.maxCutoffPlusOne; positivity
  refine
    { p_prime := hp, e_pos := he, M₀_eq := rfl, m_pos := hm, fRem_len := hf_len, fRem_lt := hf_lt,
      tables_nonempty := ht_ne, tables_weights_len := ht_len, tables_weights_bound := ht_bd,
      tables_nonneg_real := ht_nn, bases_poly_len := hb_len, bases_poly_lt := hb_lt,
      aff_len_pos := fun iv hiv => by
        simp only [inp, buildKiltzNodeInput, buildKiltzNodeInputRaw, KiltzBoxSpec.kiltzAffIntervals,
          List.mem_ofFn] at hiv
        obtain ⟨i, rfl⟩ := hiv; dsimp only; have := hlo i; omega,
      potential_posDef := potential_posDef_of_lowerBound inp hc_pos fun x => by
        have hpe : inp.potentialR (-x) = inp.potentialR x := hpot_even x
        have hp0 : inp.potentialR 0 = 0 := hpot_zero
        rw [hpe, hp0, sub_zero, add_self_div_two]; exact S.potentialR_lowerBound M₀ x,
      massBound_pos := Nat.one_le_pow _ _ (by omega),
      mass_summable := (S.mass_summable_and_bound M₀).1,
      mass_bound := (S.mass_summable_and_bound M₀).2,
      quad_box := fun z hq => S.inQuadRegion_boundC M₀ z hq,
      bases_exp_pos := hb_pos, bases_exp_sum := hb_sum,
      pad_len_eq := List.length_replicate,
      pad_dom_gauss := le_max_left _ _,
      pad_dom_exp := (le_max_left _ _).trans (le_max_right _ _),
      pad_dom_dim := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      pad_dom_primes := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _),
      pad_dom_jw := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _) }

end LHalf2.SingleLevelLayout
