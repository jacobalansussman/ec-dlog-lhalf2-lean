import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Theorem O: Even-Character Vanishing, Galois φ(b-1) Support Lower Bound & p-adic Obstruction

Formalizes:
1. `standard_lift_even_char_vanishes`: for any odd prime `b` and any nontrivial even
   multiplicative character `χ : (ZMod b)ˣ →* ℂ`, `∑ u, (u.val.val : ℂ) * χ u = 0`
   (free 2× speedup on Kiltz's standard CRT lift).
2. `card_units_zmod_eq_totient`, `totient_achieved_on_units`, `galois_orbit_support_lb`,
   and `fourier_galois_support_lb`: exact `φ(m)` character-support lower bound and matching
   optimality on `(ZMod m)ˣ`.
3. `coprime_self_sub_one`, `pow_mod_pred_eq_one`, `teichmuller_not_padic_continuous`, and
   `p_adic_teichmuller_obstruction`: native `p`-adic continuity obstruction for `(p - 1)`-periodic
   lifts.
-/

namespace LHalf2CompactV3.CyclotomicTraceLowerBound

open scoped BigOperators

/-! ### 1. Free 2× Even-Character Vanishing on the Standard CRT Lift -/

private lemma sum_nontrivial_char_eq_zero {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂ) (hnt : ∃ v : G, χ v ≠ 1) :
    ∑ u : G, χ u = 0 := by
  obtain ⟨v, hv⟩ := hnt
  have hshift : ∑ u : G, χ (v * u) = ∑ u : G, χ u :=
    Fintype.sum_equiv (Equiv.mulLeft v) _ _ (fun _ => rfl)
  have hmul : χ v * ∑ u : G, χ u = ∑ u : G, χ u := by
    rw [Finset.mul_sum]
    simpa only [map_mul] using hshift
  have hzero : (χ v - 1) * ∑ u : G, χ u = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hv)

private lemma zmod_unit_val_add_neg_val {b : ℕ} [Fact b.Prime] (u : (ZMod b)ˣ) :
    u.val.val + (-u).val.val = b := by
  have hb_pos : 0 < b := (Fact.out : b.Prime).pos
  haveI : NeZero b := ⟨Nat.pos_iff_ne_zero.mp hb_pos⟩
  have hne0 : (u : ZMod b) ≠ 0 := Units.ne_zero u
  have hneg_ne0 : ((-u : (ZMod b)ˣ) : ZMod b) ≠ 0 := by
    rw [Units.val_neg]
    exact neg_ne_zero.mpr hne0
  have hu_pos : 1 ≤ u.val.val := by
    have hnz : u.val.val ≠ 0 := fun h => hne0 ((ZMod.val_eq_zero _).mp h)
    omega
  have hnu_pos : 1 ≤ (-u).val.val := by
    have hnz : (-u).val.val ≠ 0 := fun h => hneg_ne0 ((ZMod.val_eq_zero _).mp h)
    omega
  have hu_lt : u.val.val < b := ZMod.val_lt _
  have hnu_lt : (-u).val.val < b := ZMod.val_lt _
  have hmod : (u.val.val + (-u).val.val) % b = 0 := by
    have hsum : (u : ZMod b) + ((-u : (ZMod b)ˣ) : ZMod b) = 0 := by
      rw [Units.val_neg, add_neg_cancel]
    have hv := congrArg ZMod.val hsum
    rw [ZMod.val_add, ZMod.val_zero] at hv
    exact hv
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hk1 : k = 1 := by nlinarith
  rw [hk, hk1, mul_one]

theorem standard_lift_even_char_vanishes {b : ℕ} [Fact b.Prime] (hb : b ≠ 2)
    (χ : (ZMod b)ˣ →* ℂ) (heven : χ (-1) = 1) (hnt : ∃ u : (ZMod b)ˣ, χ u ≠ 1) :
    ∑ u : (ZMod b)ˣ, ((u.val.val : ℕ) : ℂ) * χ u = 0 := by
  have _ : 2 < b := lt_of_le_of_ne (Fact.out : b.Prime).two_le hb.symm
  have hsum0 : ∑ u : (ZMod b)ˣ, χ u = 0 := sum_nontrivial_char_eq_zero χ hnt
  let S : ℂ := ∑ u : (ZMod b)ˣ, ((u.val.val : ℕ) : ℂ) * χ u
  have hreidx : ∑ u : (ZMod b)ˣ, (((-u).val.val : ℕ) : ℂ) * χ u = S := by
    have h1 := Fintype.sum_equiv (Equiv.mulLeft (-1 : (ZMod b)ˣ))
      (fun u : (ZMod b)ˣ => ((((-1 : (ZMod b)ˣ) * u).val.val : ℕ) : ℂ) *
        χ ((-1 : (ZMod b)ˣ) * u))
      (fun u : (ZMod b)ˣ => ((u.val.val : ℕ) : ℂ) * χ u)
      (fun _ => rfl)
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun u _ => ?_
    have hneg_eq : (-1 : (ZMod b)ˣ) * u = -u := by
      apply Units.ext
      simp
    dsimp only
    rw [map_mul, heven, one_mul, hneg_eq]
  have h2S : (2 : ℂ) * S = 0 := by
    calc (2 : ℂ) * S
        = S + S := two_mul S
      _ = (∑ u : (ZMod b)ˣ, ((u.val.val : ℕ) : ℂ) * χ u) +
          (∑ u : (ZMod b)ˣ, (((-u).val.val : ℕ) : ℂ) * χ u) := by rw [hreidx]
      _ = ∑ u : (ZMod b)ˣ,
            (((u.val.val : ℕ) : ℂ) + (((-u).val.val : ℕ) : ℂ)) * χ u := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ u : (ZMod b)ˣ, (b : ℂ) * χ u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have hadd : ((u.val.val : ℕ) : ℂ) + (((-u).val.val : ℕ) : ℂ) = (b : ℂ) := by
              exact_mod_cast zmod_unit_val_add_neg_val u
            rw [hadd]
      _ = (b : ℂ) * ∑ u : (ZMod b)ˣ, χ u := by rw [← Finset.mul_sum]
      _ = 0 := by rw [hsum0, mul_zero]
  exact (mul_eq_zero.mp h2S).resolve_left two_ne_zero

/-! ### 2. Exact Galois `φ(m)` Character-Support Lower Bound & Optimality -/

theorem card_units_zmod_eq_totient (m : ℕ) [NeZero m] :
    Fintype.card (ZMod m)ˣ = Nat.totient m :=
  ZMod.card_units_eq_totient m

theorem totient_achieved_on_units (m : ℕ) [NeZero m] :
    (Finset.univ.image (fun u : (ZMod m)ˣ => (u : ZMod m))).card = Nat.totient m := by
  rw [Finset.card_image_of_injective _ Units.val_injective, Finset.card_univ,
    card_units_zmod_eq_totient]

theorem galois_orbit_support_lb {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (h1 : (1 : ZMod m) ∈ S)
    (hclosed : ∀ u : (ZMod m)ˣ, ∀ a ∈ S, (u : ZMod m) * a ∈ S) :
    Nat.totient m ≤ S.card := by
  rw [← totient_achieved_on_units m]
  refine Finset.card_le_card ?_
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
  simpa using hclosed u 1 h1

theorem fourier_galois_support_lb {m : ℕ} [NeZero m] {K : Type*} [Field K] [DecidableEq K]
    (σ : (ZMod m)ˣ → (K →+* K)) (c : ZMod m → K)
    (hc1 : c 1 ≠ 0)
    (heq : ∀ u : (ZMod m)ˣ, c (u : ZMod m) = σ u (c 1)) :
    Nat.totient m ≤ (Finset.univ.filter (fun a : ZMod m => c a ≠ 0)).card := by
  rw [← totient_achieved_on_units m]
  refine Finset.card_le_card ?_
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [heq u]
  exact (map_ne_zero (σ u)).mpr hc1

/-! ### 3. Native `p`-adic Teichmüller Continuity Obstruction -/

theorem coprime_self_sub_one {p : ℕ} (hp : 2 ≤ p) : Nat.Coprime p (p - 1) := by
  have h : p = (p - 1) + 1 := by omega
  rw [h]
  exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)

theorem pow_mod_pred_eq_one {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (p : ZMod (p - 1)) ^ k = 1 := by
  have h : p = (p - 1) + 1 := by omega
  have hp1 : (p : ZMod (p - 1)) = 1 := by
    calc (p : ZMod (p - 1))
        = (((p - 1) + 1 : ℕ) : ZMod (p - 1)) := by rw [← h]
      _ = ((p - 1 : ℕ) : ZMod (p - 1)) + 1 := by push_cast; rfl
      _ = 0 + 1 := by rw [ZMod.natCast_self]
      _ = 1 := zero_add 1
  rw [hp1, one_pow]

theorem teichmuller_not_padic_continuous {α : Type*} {p : ℕ} (hp : 2 ≤ p)
    (g : ℕ → α) (hper : ∀ a b, a % (p - 1) = b % (p - 1) → g a = g b)
    (hsep : g 1 ≠ g 0) (k : ℕ) :
    g (p ^ k) = g 1 ∧ g (p ^ k) ≠ g 0 := by
  have hcast : ((p ^ k : ℕ) : ZMod (p - 1)) = ((1 : ℕ) : ZMod (p - 1)) := by
    simpa [Nat.cast_pow, Nat.cast_one] using pow_mod_pred_eq_one hp k
  have hmod : p ^ k % (p - 1) = 1 % (p - 1) :=
    (ZMod.natCast_eq_natCast_iff' (p ^ k) 1 (p - 1)).mp hcast
  have hgk : g (p ^ k) = g 1 := hper (p ^ k) 1 hmod
  exact ⟨hgk, hgk.symm ▸ hsep⟩

theorem p_adic_teichmuller_obstruction {α : Type*} {p : ℕ} (hp : 2 ≤ p)
    (g : ℕ → α) (hper : ∀ a b, a % (p - 1) = b % (p - 1) → g a = g b)
    (hsep : g 1 ≠ g 0) :
    Nat.Coprime p (p - 1) ∧
    (∀ k : ℕ, (p : ZMod (p - 1)) ^ k = 1) ∧
    (∀ k : ℕ, g (p ^ k) = g 1 ∧ g (p ^ k) ≠ g 0) :=
  ⟨coprime_self_sub_one hp, pow_mod_pred_eq_one hp,
   teichmuller_not_padic_continuous hp g hper hsep⟩

end LHalf2CompactV3.CyclotomicTraceLowerBound
