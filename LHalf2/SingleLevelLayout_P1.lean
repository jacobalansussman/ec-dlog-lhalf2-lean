import LHalf2.BoxPartition
import Sqrt12.QuadFormBuild
import Sqrt12.ShellWeightPT

/-!
# Kiltz Single-Level Box Layout: Variables, Tables, & Intervals (`SingleLevelLayout_P1`)

Defines `KiltzBoxSpec` for one radix-`Y` box of Kiltz Section 2.1–2.2 (`d` rows, `g` base-`B`
levels, `B = A^2 + 1`, `Y = B^g`, `dim = d + 2 * d * g`), the coordinate bijection `dimEquiv`
/ `tupleEquiv`, the `g` level quadratic tables plus 1 top-ball table (`kiltzQuadTables`), and
the `d` affine row intervals (`kiltzAffIntervals`).
-/

namespace LHalf2.SingleLevelLayout

open Finset BigOperators Matrix
open Sqrt12.NodeTypes Sqrt12.QuadFormBuild Sqrt12.ModularShell Sqrt12.ShellWeightPT
open LHalf2.BoxPartition

/-- Compact abbreviation for a Kiltz `(vw, z)` tuple of `g` digit-pair levels and `d` top carries. -/
abbrev KiltzTuple (α : Type*) (d g : ℕ) :=
  (Fin g → (Fin d → α) × (Fin d → α)) × (Fin d → α)

/-- Combinatorial specification of one radix-`Y` box in Kiltz Section 2.1–2.2. -/
structure KiltzBoxSpec where
  d : ℕ
  g : ℕ
  A : ℕ
  V_top : ℕ
  lo : Fin d → ℤ
  hi : Fin d → ℤ

namespace KiltzBoxSpec

def B (S : KiltzBoxSpec) : ℕ := S.A ^ 2 + 1
def Y (S : KiltzBoxSpec) : ℕ := S.B ^ S.g
def dim (S : KiltzBoxSpec) : ℕ := S.d + 2 * S.d * S.g

def topVar (S : KiltzBoxSpec) (i : Fin S.d) : Fin S.dim :=
  ⟨i.val, by unfold dim; omega⟩

private lemma pair_idx_lt (S : KiltzBoxSpec) (ν : Fin S.g) (i : Fin S.d) :
    ν.val * S.d + i.val < S.g * S.d := by
  have h1 : (ν.val + 1) * S.d ≤ S.g * S.d := Nat.mul_le_mul_right S.d ν.isLt
  nlinarith only [h1, i.isLt]

def vVar (S : KiltzBoxSpec) (ν : Fin S.g) (i : Fin S.d) : Fin S.dim :=
  ⟨S.d + 2 * (ν.val * S.d + i.val), by
    unfold dim
    have h1 := S.pair_idx_lt ν i
    have h2 : 2 * S.d * S.g = 2 * (S.g * S.d) := by ring
    omega⟩

def wVar (S : KiltzBoxSpec) (ν : Fin S.g) (i : Fin S.d) : Fin S.dim :=
  ⟨S.d + 2 * (ν.val * S.d + i.val) + 1, by
    unfold dim
    have h1 := S.pair_idx_lt ν i
    have h2 : 2 * S.d * S.g = 2 * (S.g * S.d) := by ring
    omega⟩

private lemma d_pos_of_fin_dim {S : KiltzBoxSpec} (k : Fin S.dim) : 0 < S.d := by
  by_contra h0
  have hd0 : S.d = 0 := by omega
  have hklt : k.val < S.d + 2 * S.d * S.g := k.isLt
  have hdim0 : S.d + 2 * S.d * S.g = 0 := by rw [hd0]; simp
  omega

/-- Canonical index bijection between top carries / `(ν, i, v-or-w)` digits and `Fin S.dim`. -/
def dimEquiv (S : KiltzBoxSpec) : Fin S.d ⊕ (Fin S.g × Fin S.d × Bool) ≃ Fin S.dim where
  toFun s := match s with
    | .inl i => S.topVar i
    | .inr (ν, i, false) => S.vVar ν i
    | .inr (ν, i, true) => S.wVar ν i
  invFun k :=
    if hk : k.val < S.d then .inl ⟨k.val, hk⟩
    else
      have hd : 0 < S.d := d_pos_of_fin_dim k
      let q := (k.val - S.d) / 2
      have hq : q < S.g * S.d := by
        have hklt : k.val < S.d + 2 * S.d * S.g := k.isLt
        have h2 : 2 * S.d * S.g = 2 * (S.g * S.d) := by ring
        omega
      .inr (⟨q / S.d, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
            ⟨q % S.d, Nat.mod_lt q hd⟩,
            decide ((k.val - S.d) % 2 ≠ 0))
  left_inv s := by
    rcases s with i | ⟨ν, i, b⟩
    · simp [topVar, i.isLt]
    · have hd : 0 < S.d := Nat.pos_of_ne_zero fun h => by have := i.isLt; omega
      have hdiv : (ν.val * S.d + i.val) / S.d = ν.val := by
        rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt i.isLt, add_zero]
      have hmod : (ν.val * S.d + i.val) % S.d = i.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      cases b
      · have hge : ¬ (S.vVar ν i).val < S.d := by simp [vVar]
        have hsub : (S.vVar ν i).val - S.d = 2 * (ν.val * S.d + i.val) := by simp [vVar]
        have hq : (2 * (ν.val * S.d + i.val)) / 2 = ν.val * S.d + i.val := by omega
        have hm : (2 * (ν.val * S.d + i.val)) % 2 = 0 := by omega
        simp only [hge, ↓reduceDIte, hsub, hq, hm, ne_eq, not_true_eq_false, decide_false,
          hdiv, hmod, Fin.eta]
      · have hge : ¬ (S.wVar ν i).val < S.d := by simp [wVar]; omega
        have hsub : (S.wVar ν i).val - S.d = 2 * (ν.val * S.d + i.val) + 1 := by simp [wVar]; omega
        have hq : (2 * (ν.val * S.d + i.val) + 1) / 2 = ν.val * S.d + i.val := by omega
        have hm : (2 * (ν.val * S.d + i.val) + 1) % 2 ≠ 0 := by omega
        simp only [hge, ↓reduceDIte, hsub, hq, decide_eq_true hm, hdiv, hmod, Fin.eta]
  right_inv k := by
    by_cases hk : k.val < S.d
    · simp [hk, topVar]
    · simp only [hk, ↓reduceDIte]
      have hdm : ((k.val - S.d) / 2) / S.d * S.d + ((k.val - S.d) / 2) % S.d = (k.val - S.d) / 2 := by
        rw [mul_comm]; exact Nat.div_add_mod _ _
      by_cases hev : (k.val - S.d) % 2 = 0
      · simp only [hev, ne_eq, not_true_eq_false, decide_false]; apply Fin.ext; simp only [vVar]; omega
      · simp only [hev, ne_eq, not_false_eq_true, decide_true]; apply Fin.ext; simp only [wVar]; omega

def toVec {α : Type*} (S : KiltzBoxSpec) (w : KiltzTuple α S.d S.g) : Fin S.dim → α :=
  fun k => match S.dimEquiv.symm k with
    | .inl i => w.2 i
    | .inr (ν, i, false) => (w.1 ν).1 i
    | .inr (ν, i, true) => (w.1 ν).2 i

def ofVec {α : Type*} (S : KiltzBoxSpec) (x : Fin S.dim → α) : KiltzTuple α S.d S.g :=
  (fun ν => (fun i => x (S.vVar ν i), fun i => x (S.wVar ν i)), fun i => x (S.topVar i))

@[simp] theorem toVec_topVar {α : Type*} (S : KiltzBoxSpec)
    (w : KiltzTuple α S.d S.g) (i : Fin S.d) : S.toVec w (S.topVar i) = w.2 i := by
  unfold toVec
  have h : S.dimEquiv.symm (S.topVar i) = .inl i := S.dimEquiv.symm_apply_apply (.inl i)
  rw [h]

@[simp] theorem toVec_vVar {α : Type*} (S : KiltzBoxSpec)
    (w : KiltzTuple α S.d S.g) (ν : Fin S.g) (i : Fin S.d) :
    S.toVec w (S.vVar ν i) = (w.1 ν).1 i := by
  unfold toVec
  have h : S.dimEquiv.symm (S.vVar ν i) = .inr (ν, i, false) :=
    S.dimEquiv.symm_apply_apply (.inr (ν, i, false))
  rw [h]

@[simp] theorem toVec_wVar {α : Type*} (S : KiltzBoxSpec)
    (w : KiltzTuple α S.d S.g) (ν : Fin S.g) (i : Fin S.d) :
    S.toVec w (S.wVar ν i) = (w.1 ν).2 i := by
  unfold toVec
  have h : S.dimEquiv.symm (S.wVar ν i) = .inr (ν, i, true) :=
    S.dimEquiv.symm_apply_apply (.inr (ν, i, true))
  rw [h]

def tupleEquiv {α : Type*} (S : KiltzBoxSpec) : KiltzTuple α S.d S.g ≃ (Fin S.dim → α) where
  toFun := S.toVec
  invFun := S.ofVec
  left_inv w := by
    apply Prod.ext
    · funext ν; apply Prod.ext <;> funext i <;> simp [ofVec]
    · funext i; simp [ofVec]
  right_inv x := by
    funext k
    have hk := S.dimEquiv.apply_symm_apply k
    unfold toVec ofVec
    cases h : S.dimEquiv.symm k with
    | inl i => rw [h] at hk; exact congrArg x hk
    | inr p => rcases p with ⟨ν, i, b⟩; cases b <;> (rw [h] at hk; exact congrArg x hk)

theorem sum_dim_eq {M : Type*} [AddCommMonoid M] (S : KiltzBoxSpec) (f : Fin S.dim → M) :
    ∑ k : Fin S.dim, f k =
      (∑ i : Fin S.d, f (S.topVar i)) +
      ∑ ν : Fin S.g, ∑ i : Fin S.d, (f (S.vVar ν i) + f (S.wVar ν i)) := by
  rw [← Equiv.sum_comp S.dimEquiv f, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, add_comm]; rfl

/-! ### Quadratic Forms, Level Tables, Top Ball Table, and Affine Intervals -/

def levelQuadForm (S : KiltzBoxSpec) (ν : Fin S.g) : QuadFormData :=
  quadSum S.dim ((List.finRange S.d).map fun i =>
    quadAdd S.dim
      (affSqToQuad S.dim (affVar S.dim (S.vVar ν i).val))
      (affSqToQuad S.dim (affVar S.dim (S.wVar ν i).val)))

def topBallQuadForm (S : KiltzBoxSpec) : QuadFormData :=
  quadSum S.dim ((List.finRange S.d).map fun i =>
    affSqToQuad S.dim (affVar S.dim (S.topVar i).val))

def levelTable (S : KiltzBoxSpec) (M₀ : ℕ) (ν : Fin S.g) : QuadTableData :=
  ⟨S.levelQuadForm ν, shellCutoff S.A S.d,
    (computeShellWeights S.A S.d).2.map fun w => w % (M₀ : ℤ)⟩

def topBallTable (S : KiltzBoxSpec) : QuadTableData :=
  ⟨S.topBallQuadForm, S.V_top, List.replicate (S.V_top + 1) 1⟩

/-- Only `g` level tables plus `1` top-ball table (NO cone levels, NO sphere table!). -/
def kiltzQuadTables (S : KiltzBoxSpec) (M₀ : ℕ) : List QuadTableData :=
  (List.finRange S.g).map (S.levelTable M₀) ++ [S.topBallTable]

theorem kiltzQuadTables_length (S : KiltzBoxSpec) (M₀ : ℕ) :
    (S.kiltzQuadTables M₀).length = S.g + 1 := by
  simp [kiltzQuadTables]

theorem levelQuadForm_evalR (S : KiltzBoxSpec) (ν : Fin S.g) (x : Fin S.dim → ℝ) :
    (S.levelQuadForm ν).evalR S.dim x =
      ∑ i : Fin S.d, (x (S.vVar ν i) ^ 2 + x (S.wVar ν i) ^ 2) := by
  unfold levelQuadForm
  rw [quadSum_evalR, List.map_map]
  simp only [Function.comp_def, quadAdd_evalR, affSqToQuad_evalR, affVar_evalR]
  exact (Fin.sum_univ_def _).symm

theorem levelQuadForm_evalZ (S : KiltzBoxSpec) (ν : Fin S.g) (z : Fin S.dim → ℤ) :
    (S.levelQuadForm ν).evalZ S.dim z =
      ∑ i : Fin S.d, (z (S.vVar ν i) ^ 2 + z (S.wVar ν i) ^ 2) := by
  have hr := S.levelQuadForm_evalR ν (fun k => (z k : ℝ))
  rw [QuadFormData.evalR_int] at hr; exact_mod_cast hr

theorem topBallQuadForm_evalR (S : KiltzBoxSpec) (x : Fin S.dim → ℝ) :
    S.topBallQuadForm.evalR S.dim x = ∑ i : Fin S.d, x (S.topVar i) ^ 2 := by
  unfold topBallQuadForm
  rw [quadSum_evalR, List.map_map]
  simp only [Function.comp_def, affSqToQuad_evalR, affVar_evalR]
  exact (Fin.sum_univ_def _).symm

theorem topBallQuadForm_evalZ (S : KiltzBoxSpec) (z : Fin S.dim → ℤ) :
    S.topBallQuadForm.evalZ S.dim z = ∑ i : Fin S.d, z (S.topVar i) ^ 2 := by
  have hr := S.topBallQuadForm_evalR (fun k => (z k : ℝ))
  rw [QuadFormData.evalR_int] at hr; exact_mod_cast hr

def rowAff (S : KiltzBoxSpec) (i : Fin S.d) : AffForm :=
  let digits := (List.finRange S.g).foldl (fun acc ν =>
    affAdd S.dim acc (affScale S.dim ((S.B : ℤ) ^ ν.val)
      (affAdd S.dim (affVar S.dim (S.vVar ν i).val)
        (affScale S.dim (S.A : ℤ) (affVar S.dim (S.wVar ν i).val))))) (affZero S.dim)
  affAdd S.dim digits (affScale S.dim (S.Y : ℤ) (affVar S.dim (S.topVar i).val))

theorem rowAff_evalZ (S : KiltzBoxSpec) (i : Fin S.d) (z : Fin S.dim → ℤ) :
    (S.rowAff i).evalZ S.dim z =
      (∑ ν : Fin S.g, (S.B : ℤ) ^ ν.val * (z (S.vVar ν i) + (S.A : ℤ) * z (S.wVar ν i))) +
      (S.Y : ℤ) * z (S.topVar i) := by
  have hfold : ∀ (l : List (Fin S.g)) (init : AffForm),
      (l.foldl (fun acc ν =>
        affAdd S.dim acc (affScale S.dim ((S.B : ℤ) ^ ν.val)
          (affAdd S.dim (affVar S.dim (S.vVar ν i).val)
            (affScale S.dim (S.A : ℤ) (affVar S.dim (S.wVar ν i).val))))) init).evalZ S.dim z =
      init.evalZ S.dim z +
        (l.map fun ν => (S.B : ℤ) ^ ν.val * (z (S.vVar ν i) + (S.A : ℤ) * z (S.wVar ν i))).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons ν rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, affAdd_evalZ, affScale_evalZ,
        affVar_evalZ]; ring
  unfold rowAff
  rw [affAdd_evalZ, hfold, affZero_evalZ, zero_add, affScale_evalZ, affVar_evalZ, Fin.sum_univ_def]

theorem rowAff_evalZ_toVec (S : KiltzBoxSpec) (i : Fin S.d) (w : KiltzTuple ℤ S.d S.g) :
    (S.rowAff i).evalZ S.dim (S.toVec w) = fullDigit S.A w.1 w.2 i := by
  rw [S.rowAff_evalZ]
  simp only [toVec_vVar, toVec_wVar, toVec_topVar, fullDigit, digitExpansion, B, Y]

def kiltzAffIntervals (S : KiltzBoxSpec) : List AffIntervalData :=
  List.ofFn fun i : Fin S.d =>
    ⟨(S.rowAff i).const, (S.rowAff i).coeffs, S.lo i, (S.hi i - S.lo i).toNat⟩

theorem kiltzAffIntervals_holds_iff (S : KiltzBoxSpec) (hlo : ∀ i, S.lo i ≤ S.hi i)
    (z : Fin S.dim → ℤ) :
    (∀ iv ∈ S.kiltzAffIntervals, iv.holds S.dim z) ↔
      ∀ i : Fin S.d, S.lo i ≤ (S.rowAff i).evalZ S.dim z ∧ (S.rowAff i).evalZ S.dim z < S.hi i := by
  simp only [kiltzAffIntervals, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun i => ?_
  have hlen : ((S.hi i - S.lo i).toNat : ℤ) = S.hi i - S.lo i :=
    Int.toNat_of_nonneg (by have := hlo i; omega)
  unfold AffIntervalData.holds AffIntervalData.evalZ AffForm.evalZ
  dsimp only; rw [hlen]; omega

end KiltzBoxSpec

end LHalf2.SingleLevelLayout
