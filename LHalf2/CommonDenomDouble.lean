import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Common Denominator Doubling (Section 6)
Formalizes Section 6 (Eq. 6.1–6.2 & Proposition 6.1) of Kiltz's L[1/2, 2] paper.
-/

namespace LHalf2.CommonDenomDouble

open scoped BigOperators

section QuadraticFrame
variable {s : ℕ}

def quadExpA (i : Fin s) (w : Fin s → ℤ) : ℤ := 2 * (w i) ^ 2 - w i * ∑ j : Fin s, w j
def quadExpB (i j : Fin s) (w : Fin s → ℤ) : ℤ := w i * w j

private lemma prod_zpow_sum {α G : Type*} [CommGroup G] [DecidableEq α]
    (t : Finset α) (a : G) (f : α → ℤ) : (∏ x ∈ t, a ^ f x) = a ^ (∑ x ∈ t, f x) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add]

private lemma sum_split_lt_gt (w : Fin s → ℤ) (k : Fin s) :
    (∑ j ∈ Finset.univ.filter (fun j => j < k), w j) + w k +
      (∑ j ∈ Finset.univ.filter (fun j => k < j), w j) = ∑ j : Fin s, w j := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have hk : w k = ∑ j : Fin s, if j = k then w j else 0 := by simp
  rw [hk, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
  · simp
  · simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]

private lemma quadExpA_eq_split (w : Fin s → ℤ) (k : Fin s) :
    quadExpA k w =
      (w k) ^ 2 + -(∑ j ∈ Finset.univ.filter (fun j => k < j), w k * w j) +
        -(∑ i ∈ Finset.univ.filter (fun i => i < k), w i * w k) := by
  have h1 : (∑ j ∈ Finset.univ.filter (fun j => k < j), w k * w j) =
      w k * ∑ j ∈ Finset.univ.filter (fun j => k < j), w j := by rw [Finset.mul_sum]
  have h2 : (∑ i ∈ Finset.univ.filter (fun i => i < k), w i * w k) =
      w k * ∑ i ∈ Finset.univ.filter (fun i => i < k), w i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm (w i) (w k)
  rw [quadExpA, h1, h2, ← sum_split_lt_gt w k]; ring

private lemma prod_filter_lt_comm {M : Type*} [CommMonoid M] (g : Fin s → Fin s → M) :
    (∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j => i < j), g i j) =
      ∏ j : Fin s, ∏ i ∈ Finset.univ.filter (fun i => i < j), g i j := by
  calc (∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j => i < j), g i j)
      = ∏ i : Fin s, ∏ j : Fin s, if i < j then g i j else 1 :=
          Finset.prod_congr rfl fun i _ => Finset.prod_filter _ _
    _ = ∏ j : Fin s, ∏ i : Fin s, if i < j then g i j else 1 := Finset.prod_comm
    _ = ∏ j : Fin s, ∏ i ∈ Finset.univ.filter (fun i => i < j), g i j :=
          Finset.prod_congr rfl fun j _ => (Finset.prod_filter _ _).symm

/-- Eq. (6.1) over any `CommGroup G` (in particular, over `Rˣ` of any `CommRing R`). -/
theorem quadFrame_eq {G : Type*} [CommGroup G]
    (b : Fin s → G) (bPair : Fin s → Fin s → G) (w : Fin s → ℤ) :
    (∏ i : Fin s, b i ^ (quadExpA i w)) *
        (∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j => i < j), bPair i j ^ (quadExpB i j w)) =
      (∏ i : Fin s, b i ^ ((w i) ^ 2)) *
        (∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j => i < j),
          (bPair i j * (b i)⁻¹ * (b j)⁻¹) ^ (w i * w j)) := by
  have hsplit :
      (∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (bPair i j * (b i)⁻¹ * (b j)⁻¹) ^ (w i * w j)) =
      (∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j => i < j), bPair i j ^ (w i * w j)) *
        (∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j => i < j), (b i)⁻¹ ^ (w i * w j)) *
        (∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j => i < j), (b j)⁻¹ ^ (w i * w j)) := by
    simp only [mul_zpow, Finset.prod_mul_distrib]
  have h1 : (∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j => i < j), (b i)⁻¹ ^ (w i * w j)) =
      ∏ k : Fin s, b k ^ (-(∑ j ∈ Finset.univ.filter (fun j => k < j), w k * w j)) :=
    Finset.prod_congr rfl fun k _ => by
      simp only [inv_zpow, ← zpow_neg, prod_zpow_sum, Finset.sum_neg_distrib]
  have h2 : (∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j => i < j), (b j)⁻¹ ^ (w i * w j)) =
      ∏ k : Fin s, b k ^ (-(∑ i ∈ Finset.univ.filter (fun i => i < k), w i * w k)) := by
    rw [prod_filter_lt_comm]
    exact Finset.prod_congr rfl fun k _ => by
      simp only [inv_zpow, ← zpow_neg, prod_zpow_sum, Finset.sum_neg_distrib]
  have hcomb : (∏ i : Fin s, b i ^ (quadExpA i w)) =
      (∏ i : Fin s, b i ^ ((w i) ^ 2)) *
        (∏ k : Fin s, b k ^ (-(∑ j ∈ Finset.univ.filter (fun j => k < j), w k * w j))) *
        (∏ k : Fin s, b k ^ (-(∑ i ∈ Finset.univ.filter (fun i => i < k), w i * w k))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by rw [← zpow_add, ← zpow_add, quadExpA_eq_split]
  rw [hsplit, h1, h2, hcomb]; simp only [quadExpB]; ac_rfl

/-- Eq. (6.1) over any `CommGroupWithZero` for nonzero bases `b i` and `bPair i j`. -/
theorem quadFrame_eq_zero {G₀ : Type*} [CommGroupWithZero G₀]
    (b : Fin s → G₀) (bPair : Fin s → Fin s → G₀) (w : Fin s → ℤ)
    (hb : ∀ i, b i ≠ 0) (hbPair : ∀ i j, i < j → bPair i j ≠ 0) :
    (∏ i : Fin s, b i ^ (quadExpA i w)) *
        (∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j => i < j), bPair i j ^ (quadExpB i j w)) =
      (∏ i : Fin s, b i ^ ((w i) ^ 2)) *
        (∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j => i < j),
          (bPair i j * (b i)⁻¹ * (b j)⁻¹) ^ (w i * w j)) := by
  let bU : Fin s → G₀ˣ := fun i => Units.mk0 (b i) (hb i)
  let bPairU : Fin s → Fin s → G₀ˣ := fun i j =>
    if h : i < j then Units.mk0 (bPair i j) (hbPair i j h) else 1
  have hU := congrArg (Units.coeHom G₀) (quadFrame_eq bU bPairU w)
  simp only [map_mul, map_prod, map_zpow, Units.coeHom_apply, Units.val_inv_eq_inv_val] at hU
  convert hU using 2
  · exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => by
      have hij : i < j := (Finset.mem_filter.mp hj).2; simp [bPairU, hij]
  · exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => by
      have hij : i < j := (Finset.mem_filter.mp hj).2; simp [bPairU, bU, hij]

end QuadraticFrame

section DoublingExponent

def eDoub : ℕ → ℕ | 0 => 1 | h + 1 => 4 * eDoub h + 1

theorem three_mul_eDoub_add_one (h : ℕ) : 3 * eDoub h + 1 = 4 ^ (h + 1) := by
  induction h with | zero => rfl | succ h ih => simp only [eDoub, pow_succ]; omega

theorem eDoub_le (h : ℕ) : eDoub h ≤ 4 ^ (h + 1) := by have := three_mul_eDoub_add_one h; omega

def degBound (deg0 C_deg : ℕ) : ℕ → ℕ | 0 => deg0 | h + 1 => 4 * degBound deg0 C_deg h + C_deg

theorem three_mul_degBound_add (deg0 C_deg h : ℕ) :
    3 * degBound deg0 C_deg h + C_deg = 4 ^ h * (3 * deg0 + C_deg) := by
  induction h with
  | zero => simp [degBound]
  | succ h ih =>
      simp only [degBound, pow_succ]
      calc 3 * (4 * degBound deg0 C_deg h + C_deg) + C_deg
          = (3 * degBound deg0 C_deg h + C_deg) * 4 := by ring
        _ = 4 ^ h * (3 * deg0 + C_deg) * 4 := by rw [ih]
        _ = 4 ^ h * 4 * (3 * deg0 + C_deg) := by ring

theorem degBound_le (deg0 C_deg h : ℕ) : degBound deg0 C_deg h ≤ 4 ^ h * (deg0 + C_deg) := by
  have hEq := three_mul_degBound_add deg0 C_deg h
  have hle : 3 * deg0 + C_deg ≤ 3 * (deg0 + C_deg) := by omega
  have hmul : 3 * degBound deg0 C_deg h ≤ 3 * (4 ^ h * (deg0 + C_deg)) := by
    calc 3 * degBound deg0 C_deg h ≤ 3 * degBound deg0 C_deg h + C_deg := Nat.le_add_right _ _
      _ = 4 ^ h * (3 * deg0 + C_deg) := hEq
      _ ≤ 4 ^ h * (3 * (deg0 + C_deg)) := Nat.mul_le_mul_left _ hle
      _ = 3 * (4 ^ h * (deg0 + C_deg)) := by ring
  omega

end DoublingExponent

section CommonDenominatorDoubling
variable {R : Type*} [CommRing R] {Vec : Type*} [AddCommGroup Vec] [Module R Vec] {s : ℕ}

def boolToNat (ϵ : Fin s → Bool) : Fin s → ℕ := fun i => if ϵ i then 1 else 0
def parityOf (w : Fin s → ℕ) : Fin s → Bool := fun i => decide (w i % 2 = 1)
def halfOf (w : Fin s → ℕ) : Fin s → ℕ := fun i => w i / 2

/-- Common denominator `D = ∏ ϵ, d ϵ * ωP ϵ` from Eq. (6.2), with division-free cofactors. -/
def commonDenom (d ωP : (Fin s → Bool) → R) : R := ∏ ϵ : Fin s → Bool, d ϵ * ωP ϵ
def denomCofactorD (d ωP : (Fin s → Bool) → R) (ϵ₀ : Fin s → Bool) : R :=
  ωP ϵ₀ * ∏ ϵ ∈ Finset.univ.erase ϵ₀, (d ϵ * ωP ϵ)
def denomCofactorOmega (d ωP : (Fin s → Bool) → R) (ϵ₀ : Fin s → Bool) : R :=
  d ϵ₀ * ∏ ϵ ∈ Finset.univ.erase ϵ₀, (d ϵ * ωP ϵ)

lemma denomCofactorD_mul (d ωP : (Fin s → Bool) → R) (ϵ₀ : Fin s → Bool) :
    denomCofactorD d ωP ϵ₀ * d ϵ₀ = commonDenom d ωP := by
  unfold denomCofactorD commonDenom
  rw [← Finset.mul_prod_erase Finset.univ (fun ϵ => d ϵ * ωP ϵ) (Finset.mem_univ ϵ₀)]; ring

lemma denomCofactorOmega_mul (d ωP : (Fin s → Bool) → R) (ϵ₀ : Fin s → Bool) :
    denomCofactorOmega d ωP ϵ₀ * ωP ϵ₀ = commonDenom d ωP := by
  unfold denomCofactorOmega commonDenom
  rw [← Finset.mul_prod_erase Finset.univ (fun ϵ => d ϵ * ωP ϵ) (Finset.mem_univ ϵ₀)]; ring

/-- Inductive common-denominator doubling construction `P_doub h w` (Proposition 6.1). -/
def P_doub (stepAdd : Vec → Vec → (Fin s → Bool) → Vec)
    (P₀ : (Fin s → Bool) → Vec) (d ωP : (Fin s → Bool) → R) : ℕ → (Fin s → ℕ) → Vec
  | 0, w => denomCofactorD d ωP (parityOf w) • P₀ (parityOf w)
  | h + 1, w =>
      let ϵ := parityOf w; let z := halfOf w
      denomCofactorOmega d ωP ϵ •
        stepAdd (P_doub stepAdd P₀ d ωP h (z + boolToNat ϵ)) (P_doub stepAdd P₀ d ωP h z) ϵ

/-- Proposition 6.1: `P_doub h w = D ^ (eDoub h) • F w` for all `w` with `∀ i, w i ≤ 2 ^ h`. -/
theorem P_doub_spec (stepAdd : Vec → Vec → (Fin s → Bool) → Vec)
    (F : (Fin s → ℕ) → Vec) (P₀ : (Fin s → Bool) → Vec) (d ωP : (Fin s → Bool) → R)
    (hScale : ∀ (c : R) (u v : Vec) (ϵ : Fin s → Bool),
      stepAdd (c • u) (c • v) ϵ = c ^ 4 • stepAdd u v ϵ)
    (hStep : ∀ (z : Fin s → ℕ) (ϵ : Fin s → Bool),
      stepAdd (F (z + boolToNat ϵ)) (F z) ϵ = ωP ϵ • F (2 • z + boolToNat ϵ))
    (hParity : ∀ ϵ : Fin s → Bool, P₀ ϵ = d ϵ • F (boolToNat ϵ)) :
    ∀ (h : ℕ) (w : Fin s → ℕ), (∀ i, w i ≤ 2 ^ h) →
      P_doub stepAdd P₀ d ωP h w = (commonDenom d ωP) ^ (eDoub h) • F w := by
  intro h; induction h with
  | zero =>
      intro w hw
      have hbw : boolToNat (parityOf w) = w := funext fun i => by
        have hi := hw i; simp only [boolToNat, parityOf] at hi ⊢
        by_cases hmod : w i % 2 = 1 <;> simp [hmod] <;> omega
      simp only [P_doub, eDoub, pow_one, hParity, smul_smul, denomCofactorD_mul, hbw]
  | succ h ih =>
      intro w hw
      set ϵ := parityOf w; set z := halfOf w
      have hz : ∀ i, z i ≤ 2 ^ h := fun i => by
        have hi := hw i; simp only [z, halfOf, pow_succ] at hi ⊢; omega
      have hzϵ : ∀ i, (z + boolToNat ϵ) i ≤ 2 ^ h := fun i => by
        have hi := hw i; simp only [Pi.add_apply, z, halfOf, ϵ, parityOf, boolToNat, pow_succ] at hi ⊢
        by_cases hmod : w i % 2 = 1 <;> simp [hmod] <;> omega
      have hwEq : 2 • z + boolToNat ϵ = w := funext fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z, halfOf, ϵ, parityOf, boolToNat]
        by_cases hmod : w i % 2 = 1 <;> simp [hmod] <;> omega
      simp only [P_doub]; rw [ih (z + boolToNat ϵ) hzϵ, ih z hz, hScale, hStep, hwEq, smul_smul, smul_smul]
      congr 1
      change denomCofactorOmega d ωP ϵ * ((commonDenom d ωP) ^ eDoub h) ^ 4 * ωP ϵ = _
      rw [eDoub, pow_add, pow_one, mul_comm 4, pow_mul, ← denomCofactorOmega_mul d ωP ϵ]; ring

/-- Kiltz line 821 variant where `d ϵ • rawStep (F (z + ϵ)) (F z) ϵ = ωP ϵ • F (2 • z + ϵ)`. -/
theorem P_doub_kiltz_spec (rawStep : Vec → Vec → (Fin s → Bool) → Vec)
    (F : (Fin s → ℕ) → Vec) (P₀ : (Fin s → Bool) → Vec) (d ωP : (Fin s → Bool) → R)
    (hScale : ∀ (c : R) (u v : Vec) (ϵ : Fin s → Bool),
      rawStep (c • u) (c • v) ϵ = c ^ 4 • rawStep u v ϵ)
    (hRaw : ∀ (z : Fin s → ℕ) (ϵ : Fin s → Bool),
      d ϵ • rawStep (F (z + boolToNat ϵ)) (F z) ϵ = ωP ϵ • F (2 • z + boolToNat ϵ))
    (hParity : ∀ ϵ : Fin s → Bool, P₀ ϵ = d ϵ • F (boolToNat ϵ)) :
    ∀ (h : ℕ) (w : Fin s → ℕ), (∀ i, w i ≤ 2 ^ h) →
      P_doub (fun u v ϵ => d ϵ • rawStep u v ϵ) P₀ d ωP h w =
        (commonDenom d ωP) ^ (eDoub h) • F w :=
  P_doub_spec (fun u v ϵ => d ϵ • rawStep u v ϵ) F P₀ d ωP
    (fun c u v ϵ => by dsimp only; rw [hScale, smul_comm]) hRaw hParity

end CommonDenominatorDoubling
end LHalf2.CommonDenomDouble
