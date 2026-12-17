import LHalf2.IsotropicPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Exact 16-Coordinate Level-2 WHT Identities & `U(2, 2)` Automorphism

Formalizes Track 2's Level-2 WHT algebraic identities on 4D odd-parity theta sums:
1. 16-point WHT character algebra, orthogonality, and `nullwerte_even_symmetry`.
2. `whtPair_oddTheta_factors`: exact factorization
   `whtPair (oddTheta M U) (oddTheta M V) a = 16 · F(U+V, a ⊕ 15) · F(U-V, a)`.
3. `riemann_level2_diff_add` (ID-1) and `riemann_level2_triple_sum` (ID-2).
4. `unitary_automorphism_l1mod4`: `Jmat² = -I`, `Jmatᵀ Jmat = I`, preserving `planeV a₀ 0 X`.
-/

namespace LHalf2CompactV2.RiemannLevel2WHT

open scoped BigOperators Matrix
noncomputable section

abbrev Eta := Fin 4 → Bool
def xorEta (a b : Eta) : Eta := fun i => xor (a i) (b i)
def allOnes : Eta := fun _ => true
def hammingWt (η : Eta) : ℕ := (Finset.univ.filter (fun i : Fin 4 => η i = true)).card
def whtSign {R : Type*} [CommRing R] (a b : Eta) : R := ∏ i : Fin 4, if a i && b i then (-1 : R) else 1
def whtPair {R : Type*} [CommRing R] (hU hV : Eta → R) (a : Eta) : R := ∑ η : Eta, whtSign a η * (hU η * hV η)

lemma xorEta_cancel_right (a b : Eta) : xorEta (xorEta a b) b = a :=
  funext fun i => by simp only [xorEta]; cases a i <;> cases b i <;> rfl

lemma whtSign_xor {R : Type*} [CommRing R] (a b η : Eta) :
    whtSign (R := R) (xorEta a b) η = whtSign a η * whtSign b η := by
  simp only [whtSign, xorEta, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    (show ∀ x y z : Bool, (if xor x y && z then (-1 : R) else 1) =
      (if x && z then (-1 : R) else 1) * (if y && z then (-1 : R) else 1) by
      intro x y z; cases x <;> cases y <;> cases z <;> simp) (a i) (b i) (η i)

lemma whtSign_comm {R : Type*} [CommRing R] (a b : Eta) : whtSign (R := R) a b = whtSign b a :=
  Finset.prod_congr rfl fun i _ => (show ∀ x y : Bool,
    (if x && y then (-1 : R) else 1) = if y && x then (-1 : R) else 1 by
    intro x y; cases x <;> cases y <;> rfl) (a i) (b i)

theorem whtSign_orthogonality {R : Type*} [CommRing R] (a b : Eta) :
    ∑ η : Eta, whtSign (R := R) a η * whtSign b η = if a = b then (16 : R) else 0 := by
  simp_rw [← whtSign_xor a b, whtSign]
  rw [← Fintype.prod_sum (fun i (x : Bool) => if xorEta a b i && x then (-1 : R) else 1)]
  have hfac : ∀ i : Fin 4, (∑ x : Bool, if xorEta a b i && x then (-1 : R) else 1) =
      if xorEta a b i then 0 else (2 : R) := fun i => by
    cases hbi : xorEta a b i <;> [simp [one_add_one_eq_two]; simp]
  simp_rw [hfac]; split_ifs with hab
  · subst hab
    have hz : ∀ i : Fin 4, xorEta a a i = false := fun i => by simp only [xorEta]; cases a i <;> rfl
    simp [hz]; norm_num
  · have hne : ∃ i : Fin 4, a i ≠ b i := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    rcases hne with ⟨i, hi⟩
    have ht : xorEta a b i = true := by
      simp only [xorEta]; cases ha : a i <;> cases hb : b i <;> simp_all
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ht])

/-- Nullwerte even-weight symmetry: if odd-weight `h0 η` vanish, `P(0,0)[a ⊕ 15] = P(0,0)[a]`. -/
theorem nullwerte_even_symmetry {R : Type*} [CommRing R] (h0 : Eta → R)
    (heven : ∀ η : Eta, hammingWt η % 2 = 1 → h0 η = 0) (a : Eta) :
    whtPair h0 h0 (xorEta a allOnes) = whtPair h0 h0 a := by
  refine Finset.sum_congr rfl fun η _ => ?_
  have hall : whtSign (R := R) allOnes η = (-1 : R) ^ hammingWt η := by
    simp only [whtSign, allOnes, hammingWt, Bool.true_and]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [whtSign_xor, hall]
  by_cases hodd : hammingWt η % 2 = 1
  · simp [heven η hodd]
  · rw [(Nat.even_iff.mpr (by omega) : Even (hammingWt η)).neg_one_pow, mul_one]

section ThetaFactorization

def intParity (n : Fin 4 → ℤ) : Eta := fun i => decide (n i % 2 = 1)
def oddVec (n : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => 2 * n i + 1
def quadForm (M : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℤ) : ℂ := ∑ i, ∑ j, (v i : ℂ) * M i j * (v j : ℂ)
def linForm (U : Fin 4 → ℂ) (v : Fin 4 → ℤ) : ℂ := ∑ i : Fin 4, U i * (v i : ℂ)
def oddExp (M : Matrix (Fin 4) (Fin 4) ℂ) (U : Fin 4 → ℂ) (n : Fin 4 → ℤ) : ℂ := Complex.exp (quadForm M (oddVec n) + linForm U (oddVec n))
def oddTheta (M : Matrix (Fin 4) (Fin 4) ℂ) (U : Fin 4 → ℂ) (η : Eta) : ℂ := ∑' n, whtSign η (intParity n) * oddExp M U n
abbrev ParitySub (a : Eta) := { p : Fin 4 → ℤ // intParity p = a }
def level2Theta (M : Matrix (Fin 4) (Fin 4) ℂ) (U : Fin 4 → ℂ) (a : Eta) : ℂ := ∑' p : ParitySub a, Complex.exp (2 * quadForm M p.1 + linForm U p.1)

theorem quadForm_parallelogram (M : Matrix (Fin 4) (Fin 4) ℂ) (p q : Fin 4 → ℤ) :
    quadForm M (p + q) + quadForm M (p - q) = 2 * quadForm M p + 2 * quadForm M q := by
  simp only [quadForm, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma linForm_add_sub (U V : Fin 4 → ℂ) (p q : Fin 4 → ℤ) :
    linForm U (p + q) + linForm V (p - q) = linForm (U + V) p + linForm (U - V) q := by
  simp only [linForm, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma int_parity_fwd (x y : ℤ) (b : Bool)
    (h : xor (decide (x % 2 = 1)) (decide (y % 2 = 1)) = b) :
    decide ((x + y + 1) % 2 = 1) = xor b true ∧ decide ((x - y) % 2 = 1) = b := by
  cases b <;> simp_all <;> omega

private lemma int_parity_inv (p q : ℤ) (b : Bool)
    (hp : decide (p % 2 = 1) = xor b true) (hq : decide (q % 2 = 1) = b) :
    2 * ((p + q - 1) / 2) + 1 = p + q ∧ 2 * ((p - q - 1) / 2) + 1 = p - q ∧
    xor (decide (((p + q - 1) / 2) % 2 = 1)) (decide (((p - q - 1) / 2) % 2 = 1)) = b := by
  cases b <;> simp_all <;> omega

private def paritySet (a : Eta) : Set ((Fin 4 → ℤ) × (Fin 4 → ℤ)) := { nm | xorEta (intParity nm.1) (intParity nm.2) = a }

private def parityBijection (a : Eta) :
    paritySet a ≃ ParitySub (xorEta a allOnes) × ParitySub a where
  toFun nm :=
    (⟨fun i => nm.1.1 i + nm.1.2 i + 1, funext fun i => (int_parity_fwd _ _ (a i) (congrFun nm.2 i)).1⟩,
     ⟨fun i => nm.1.1 i - nm.1.2 i, funext fun i => (int_parity_fwd _ _ (a i) (congrFun nm.2 i)).2⟩)
  invFun pq :=
    ⟨(fun i => (pq.1.1 i + pq.2.1 i - 1) / 2, fun i => (pq.1.1 i - pq.2.1 i - 1) / 2),
      funext fun i => (int_parity_inv _ _ (a i) (congrFun pq.1.2 i) (congrFun pq.2.2 i)).2.2⟩
  left_inv nm := Subtype.ext (Prod.ext (funext fun i => by dsimp; omega) (funext fun i => by dsimp; omega))
  right_inv pq := Prod.ext
    (Subtype.ext (funext fun i => by
      have h := int_parity_inv _ _ (a i) (congrFun pq.1.2 i) (congrFun pq.2.2 i); dsimp; omega))
    (Subtype.ext (funext fun i => by
      have h := int_parity_inv _ _ (a i) (congrFun pq.1.2 i) (congrFun pq.2.2 i); dsimp; omega))

private lemma oddExp_mul_factor (M : Matrix (Fin 4) (Fin 4) ℂ) (U V : Fin 4 → ℂ) (a : Eta)
    (pq : ParitySub (xorEta a allOnes) × ParitySub a) :
    oddExp M U ((parityBijection a).symm pq).1.1 * oddExp M V ((parityBijection a).symm pq).1.2 =
    Complex.exp (2 * quadForm M pq.1.1 + linForm (U + V) pq.1.1) *
      Complex.exp (2 * quadForm M pq.2.1 + linForm (U - V) pq.2.1) := by
  have h1 : oddVec ((parityBijection a).symm pq).1.1 = pq.1.1 + pq.2.1 := funext fun i =>
    (int_parity_inv _ _ (a i) (congrFun pq.1.2 i) (congrFun pq.2.2 i)).1
  have h2 : oddVec ((parityBijection a).symm pq).1.2 = pq.1.1 - pq.2.1 := funext fun i =>
    (int_parity_inv _ _ (a i) (congrFun pq.1.2 i) (congrFun pq.2.2 i)).2.1
  simp only [oddExp, h1, h2, ← Complex.exp_add]
  congr 1; linear_combination quadForm_parallelogram M pq.1.1 pq.2.1 + linForm_add_sub U V pq.1.1 pq.2.1

private lemma summable_norm_factor {α β : Type*} [Nonempty β] (f : α → ℂ) (g : β → ℂ)
    (hfg : Summable fun p : α × β => ‖f p.1 * g p.2‖) (hg0 : ∀ b, g b ≠ 0) :
    Summable fun a => ‖f a‖ := by
  obtain ⟨b₀⟩ := ‹Nonempty β›
  have hslice : Summable fun a => ‖f a‖ * ‖g b₀‖ := by
    simpa only [Function.comp_def, norm_mul] using
      hfg.comp_injective (i := fun a => (a, b₀)) (fun _ _ h => (Prod.mk.inj h).1)
  simpa [mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hg0 b₀))] using hslice.mul_right (‖g b₀‖⁻¹)

private lemma whtSign_norm (a b : Eta) : ‖whtSign (R := ℂ) a b‖ = 1 := by
  simp only [whtSign, norm_prod]
  exact Finset.prod_eq_one fun i _ => (show ∀ x y : Bool, ‖if x && y then (-1 : ℂ) else 1‖ = 1 by
    intro x y; cases x <;> cases y <;> simp) (a i) (b i)

private lemma paritySub_nonempty (b : Eta) : Nonempty (ParitySub b) :=
  ⟨⟨fun i => if b i then 1 else 0, funext fun i =>
    (show ∀ x : Bool, decide ((if x then (1 : ℤ) else 0) % 2 = 1) = x by decide) (b i)⟩⟩

private lemma whtPair_oddTheta_indicator (M : Matrix (Fin 4) (Fin 4) ℂ) (U V : Fin 4 → ℂ)
    (hU : Summable fun n => ‖oddExp M U n‖) (hV : Summable fun m => ‖oddExp M V m‖) (a : Eta) :
    whtPair (oddTheta M U) (oddTheta M V) a = ∑' nm : (Fin 4 → ℤ) × (Fin 4 → ℤ),
      (paritySet a).indicator (fun nm => (16 : ℂ) * (oddExp M U nm.1 * oddExp M V nm.2)) nm := by
  have hTU : ∀ η, Summable fun n => ‖whtSign (R := ℂ) η (intParity n) * oddExp M U n‖ :=
    fun η => by simpa [norm_mul, whtSign_norm] using hU
  have hTV : ∀ η, Summable fun m => ‖whtSign (R := ℂ) η (intParity m) * oddExp M V m‖ :=
    fun η => by simpa [norm_mul, whtSign_norm] using hV
  have hPN : Summable fun nm : (Fin 4 → ℤ) × (Fin 4 → ℤ) => ‖oddExp M U nm.1 * oddExp M V nm.2‖ := by
    simpa only [norm_mul] using hU.mul_of_nonneg hV (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  unfold whtPair oddTheta
  have hmul : ∀ η : Eta, whtSign (R := ℂ) a η * ((∑' n, whtSign η (intParity n) * oddExp M U n) *
      (∑' m, whtSign η (intParity m) * oddExp M V m)) = ∑' nm : (Fin 4 → ℤ) × (Fin 4 → ℤ),
      (whtSign (R := ℂ) a η * whtSign (xorEta (intParity nm.1) (intParity nm.2)) η) *
        (oddExp M U nm.1 * oddExp M V nm.2) := fun η => by
    rw [tsum_mul_tsum_of_summable_norm (hTU η) (hTV η), ← tsum_mul_left]
    exact tsum_congr fun nm => by
      rw [whtSign_xor, whtSign_comm (intParity nm.1) η, whtSign_comm (intParity nm.2) η]; ring
  simp_rw [hmul]
  rw [← Summable.tsum_finsetSum (fun η _ => Summable.of_norm
    (by simpa only [norm_mul, whtSign_norm, one_mul] using hPN))]
  refine tsum_congr fun nm => ?_
  rw [← Finset.sum_mul, whtSign_orthogonality]
  by_cases h : xorEta (intParity nm.1) (intParity nm.2) = a <;>
    simp [Set.indicator, paritySet, h, Ne.symm]

/-- **Exact 16-Coordinate Level-2 WHT Factorization:**
`whtPair (oddTheta M U) (oddTheta M V) a = 16 · F(U+V, a ⊕ 15) · F(U-V, a)`. -/
theorem whtPair_oddTheta_factors (M : Matrix (Fin 4) (Fin 4) ℂ) (U V : Fin 4 → ℂ)
    (hU : Summable fun n => ‖oddExp M U n‖) (hV : Summable fun m => ‖oddExp M V m‖) (a : Eta) :
    whtPair (oddTheta M U) (oddTheta M V) a =
      16 * level2Theta M (U + V) (xorEta a allOnes) * level2Theta M (U - V) a := by
  let f : ParitySub (xorEta a allOnes) → ℂ := fun p =>
    Complex.exp (2 * quadForm M p.1 + linForm (U + V) p.1)
  let g : ParitySub a → ℂ := fun q => Complex.exp (2 * quadForm M q.1 + linForm (U - V) q.1)
  have hPN : Summable fun nm : (Fin 4 → ℤ) × (Fin 4 → ℤ) => ‖oddExp M U nm.1 * oddExp M V nm.2‖ := by
    simpa only [norm_mul] using hU.mul_of_nonneg hV (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hPQ : Summable fun pq : ParitySub (xorEta a allOnes) × ParitySub a => ‖f pq.1 * g pq.2‖ := by
    simpa only [Function.comp_def, oddExp_mul_factor] using
      (parityBijection a).symm.summable_iff.mpr (hPN.subtype (paritySet a))
  haveI := paritySub_nonempty (xorEta a allOnes); haveI := paritySub_nonempty a
  have hSP : Summable fun p => ‖f p‖ := summable_norm_factor f g hPQ (fun _ => Complex.exp_ne_zero _)
  have hSQ : Summable fun q => ‖g q‖ := summable_norm_factor g f
    (by simpa only [Function.comp_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      mul_comm] using (Equiv.prodComm _ _).summable_iff.mpr hPQ) (fun _ => Complex.exp_ne_zero _)
  rw [whtPair_oddTheta_indicator M U V hU hV a,
      ← tsum_subtype (paritySet a) (fun nm => (16 : ℂ) * (oddExp M U nm.1 * oddExp M V nm.2)),
      tsum_mul_left, ← (parityBijection a).symm.tsum_eq]
  have hfg : (∑' pq, oddExp M U ((parityBijection a).symm pq).1.1 *
        oddExp M V ((parityBijection a).symm pq).1.2) = (∑' p, f p) * (∑' q, g q) := by
    rw [tsum_mul_tsum_of_summable_norm hSP hSQ]; exact tsum_congr fun pq => oddExp_mul_factor M U V a pq
  rw [hfg, mul_assoc]; rfl

/-- **ID-1 (Differential-Addition):** `P(X+Y, X-Y)[a] · P(0, 0)[a] = P(X, X)[a] · P(Y, Y)[a ⊕ 15]`. -/
theorem riemann_level2_diff_add (M : Matrix (Fin 4) (Fin 4) ℂ) (X Y : Fin 4 → ℂ)
    (hXYp : Summable fun n => ‖oddExp M (X + Y) n‖) (hXYm : Summable fun n => ‖oddExp M (X - Y) n‖)
    (hX : Summable fun n => ‖oddExp M X n‖) (hY : Summable fun n => ‖oddExp M Y n‖)
    (h0 : Summable fun n => ‖oddExp M 0 n‖) (a : Eta) :
    whtPair (oddTheta M (X + Y)) (oddTheta M (X - Y)) a * whtPair (oddTheta M 0) (oddTheta M 0) a =
    whtPair (oddTheta M X) (oddTheta M X) a * whtPair (oddTheta M Y) (oddTheta M Y) (xorEta a allOnes) := by
  rw [whtPair_oddTheta_factors M (X + Y) (X - Y) hXYp hXYm a,
      whtPair_oddTheta_factors M 0 0 h0 h0 a, whtPair_oddTheta_factors M X X hX hX a,
      whtPair_oddTheta_factors M Y Y hY hY (xorEta a allOnes), xorEta_cancel_right]
  have h1 : (X + Y) + (X - Y) = X + X := funext fun i => by simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h2 : (X + Y) - (X - Y) = Y + Y := funext fun i => by simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [h1, h2, add_zero, sub_zero, sub_self, sub_self]; ring

/-- **ID-2 (Triple-Sum):** `P(X+Y+Z, X)[a] · P(Y-Z, 0)[a] = P(X+Y, X+Z)[a] · P(Y, Z)[a ⊕ 15]`. -/
theorem riemann_level2_triple_sum (M : Matrix (Fin 4) (Fin 4) ℂ) (X Y Z : Fin 4 → ℂ)
    (hXYZ : Summable fun n => ‖oddExp M (X + Y + Z) n‖) (hX : Summable fun n => ‖oddExp M X n‖)
    (hYZ : Summable fun n => ‖oddExp M (Y - Z) n‖) (h0 : Summable fun n => ‖oddExp M 0 n‖)
    (hXY : Summable fun n => ‖oddExp M (X + Y) n‖) (hXZ : Summable fun n => ‖oddExp M (X + Z) n‖)
    (hY : Summable fun n => ‖oddExp M Y n‖) (hZ : Summable fun n => ‖oddExp M Z n‖) (a : Eta) :
    whtPair (oddTheta M (X + Y + Z)) (oddTheta M X) a * whtPair (oddTheta M (Y - Z)) (oddTheta M 0) a =
    whtPair (oddTheta M (X + Y)) (oddTheta M (X + Z)) a * whtPair (oddTheta M Y) (oddTheta M Z) (xorEta a allOnes) := by
  rw [whtPair_oddTheta_factors M (X + Y + Z) X hXYZ hX a,
      whtPair_oddTheta_factors M (Y - Z) 0 hYZ h0 a,
      whtPair_oddTheta_factors M (X + Y) (X + Z) hXY hXZ a,
      whtPair_oddTheta_factors M Y Z hY hZ (xorEta a allOnes), xorEta_cancel_right]
  have h1 : (X + Y + Z) + X = (X + Y) + (X + Z) := funext fun i => by simp only [Pi.add_apply]; ring
  have h2 : (X + Y + Z) - X = Y + Z := funext fun i => by simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h3 : (X + Y) - (X + Z) = Y - Z := funext fun i => by simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [h1, h2, h3, add_zero, sub_zero]; ring

end ThetaFactorization

section UnitaryAutomorphism

def Jmat : Matrix (Fin 4) (Fin 4) ℤ := ![![0, 0, -1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, -1, 0, 0]]
def JmatZMod (ℓ : ℕ) : Matrix (Fin 4) (Fin 4) (ZMod ℓ) := Jmat.map (Int.castRingHom (ZMod ℓ))

theorem Jmat_sq : Jmat * Jmat = -1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
theorem Jmat_transpose_mul : Jmat.transpose * Jmat = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide

theorem JmatZMod_mulVec_uVec {ℓ : ℕ} {a₀ : ZMod ℓ} (ha : a₀ ^ 2 = -1) (X : ZMod ℓ) :
    JmatZMod ℓ *ᵥ LHalf2.uVec a₀ 0 X = (-a₀) • LHalf2.uVec a₀ 0 X := by
  funext i; fin_cases i <;> simp [JmatZMod, Jmat, LHalf2.uVec, LHalf2.e₁, LHalf2.d₂,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring_nf <;> simp [ha]

theorem JmatZMod_mulVec_vVec {ℓ : ℕ} {a₀ : ZMod ℓ} (ha : a₀ ^ 2 = -1) (X : ZMod ℓ) :
    JmatZMod ℓ *ᵥ LHalf2.vVec a₀ 0 X = a₀ • LHalf2.vVec a₀ 0 X := by
  funext i; fin_cases i <;> simp [JmatZMod, Jmat, LHalf2.vVec, LHalf2.e₂, LHalf2.d₁,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring_nf <;> simp [ha]

/-- **`ℓ ≡ 1 (mod 4)` Unitary `U(2, 2)` Automorphism:**
`Jmat² = -I`, `Jmatᵀ Jmat = I`, and `Jmat` preserves `planeV a₀ 0 X` when `a₀² = -1`. -/
theorem unitary_automorphism_l1mod4 {ℓ : ℕ} [Fact ℓ.Prime] {a₀ : ZMod ℓ}
    (ha : a₀ ^ 2 = -1) (X : ZMod ℓ) :
    Jmat * Jmat = -1 ∧ Jmat.transpose * Jmat = 1 ∧
      ∀ w ∈ LHalf2.planeV a₀ 0 X, JmatZMod ℓ *ᵥ w ∈ LHalf2.planeV a₀ 0 X := by
  refine ⟨Jmat_sq, Jmat_transpose_mul, fun w hw => ?_⟩
  rcases (LHalf2.mem_planeV_iff w).mp hw with ⟨α, β, rfl⟩
  rw [LHalf2.mem_planeV_iff]; refine ⟨α * (-a₀), β * a₀, ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      JmatZMod_mulVec_uVec ha X, JmatZMod_mulVec_vVec ha X, smul_smul, smul_smul]

end UnitaryAutomorphism
end
end LHalf2CompactV2.RiemannLevel2WHT
