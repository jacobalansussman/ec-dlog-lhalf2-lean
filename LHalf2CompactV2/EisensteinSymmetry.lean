import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Exact Eisenstein `A₂` Lattice Symmetry & 48× Sturm Tightening

For `A : ℕ` and `eisensteinMod A := A ^ 2 + A + 1`, proves form definiteness,
order-6 rotation `rot6` and residue action `-A`, finite shell invariance,
exact orbit-size-6 count `(B + 5) / 6`, and 48× / (9/4)× Sturm ratios.
-/

namespace LHalf2CompactV2.EisensteinSymmetry

abbrev eisensteinMod (A : ℕ) : ℕ := A ^ 2 + A + 1
def eisensteinForm (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2
def rot6 (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1 + p.2)
def eisensteinUnit (A : ℕ) : ZMod (eisensteinMod A) := -(A : ZMod (eisensteinMod A))
def eisensteinRes (A : ℕ) (p : ℤ × ℤ) : ZMod (eisensteinMod A) :=
  (p.1 : ZMod (eisensteinMod A)) - (A : ZMod (eisensteinMod A)) * (p.2 : ZMod (eisensteinMod A))

/-! ### 1. Modulus, Quadratic Form & Order-6 Rotation -/

lemma eisensteinMod_pos (A : ℕ) : 0 < eisensteinMod A := Nat.succ_pos _
lemma eisensteinMod_ge_three {A : ℕ} (hA : 1 ≤ A) : 3 ≤ eisensteinMod A := by
  dsimp [eisensteinMod]; nlinarith
lemma two_mul_eisensteinForm (p : ℤ × ℤ) :
    2 * eisensteinForm p = p.1 ^ 2 + p.2 ^ 2 + (p.1 + p.2) ^ 2 := by
  dsimp [eisensteinForm]; ring

theorem eisensteinForm_nonneg (p : ℤ × ℤ) : 0 ≤ eisensteinForm p := by
  have h := two_mul_eisensteinForm p
  nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg (p.1 + p.2)]

theorem eisensteinForm_eq_zero_iff (p : ℤ × ℤ) : eisensteinForm p = 0 ↔ p = (0, 0) := by
  constructor
  · intro hp; have h := two_mul_eisensteinForm p
    have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg (p.1 + p.2)]
    have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg (p.1 + p.2)]
    exact Prod.ext h1 h2
  · rintro rfl; simp [eisensteinForm]

theorem rot6_pow_three (p : ℤ × ℤ) : (rot6^[3]) p = (-p.1, -p.2) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, rot6]
  exact Prod.ext (by ring) (by ring)

theorem rot6_pow_six (p : ℤ × ℤ) : (rot6^[6]) p = p := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, rot6]
  exact Prod.ext (by ring) (by ring)

theorem rot6_preserves_form (p : ℤ × ℤ) : eisensteinForm (rot6 p) = eisensteinForm p := by
  dsimp [rot6, eisensteinForm]; ring

/-! ### 2. Residue Action & Order-6 Unit in `ZMod (A^2 + A + 1)` -/

lemma A_sq_add_A_add_one (A : ℕ) :
    (A : ZMod (eisensteinMod A)) ^ 2 + (A : ZMod (eisensteinMod A)) + 1 = 0 := by
  have h : ((A ^ 2 + A + 1 : ℕ) : ZMod (eisensteinMod A)) = 0 := ZMod.natCast_self _
  push_cast at h; exact h
lemma eisensteinUnit_rel (A : ℕ) : eisensteinUnit A ^ 2 - eisensteinUnit A + 1 = 0 := by
  dsimp [eisensteinUnit]; linear_combination A_sq_add_A_add_one A
theorem rot6_res_action (A : ℕ) (p : ℤ × ℤ) :
    eisensteinRes A (rot6 p) = (-(A : ZMod (eisensteinMod A))) * eisensteinRes A p := by
  dsimp [eisensteinRes, rot6]; push_cast
  linear_combination -(p.2 : ZMod (eisensteinMod A)) * A_sq_add_A_add_one A
theorem eisenstein_unit_pow_three (A : ℕ) : (-(A : ZMod (eisensteinMod A))) ^ 3 = -1 := by
  linear_combination -((A : ZMod (eisensteinMod A)) - 1) * A_sq_add_A_add_one A
theorem eisenstein_unit_pow_six (A : ℕ) : (-(A : ZMod (eisensteinMod A))) ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, eisenstein_unit_pow_three]; norm_num
lemma eisensteinUnit_pow_mod_six (A k : ℕ) : eisensteinUnit A ^ k = eisensteinUnit A ^ (k % 6) := by
  conv_lhs => rw [← Nat.div_add_mod k 6]
  rw [pow_add, pow_mul, show eisensteinUnit A ^ 6 = 1 from eisenstein_unit_pow_six A,
    one_pow, one_mul]

/-! ### 3. Finite Shell Set & Rotation Invariance -/

def eisensteinShellSet (A : ℕ) (z : ZMod (eisensteinMod A)) (j : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(j : ℤ)) (j : ℤ) ×ˢ Finset.Icc (-(j : ℤ)) (j : ℤ)).filter fun p =>
    eisensteinForm p = (j : ℤ) ∧ eisensteinRes A p = z

def eisensteinShellCount (A : ℕ) (z : ZMod (eisensteinMod A)) (j : ℕ) : ℕ :=
  (eisensteinShellSet A z j).card

lemma bounds_of_sq_le_two_mul {x : ℤ} {j : ℕ} (h : x ^ 2 ≤ 2 * (j : ℤ)) :
    -(j : ℤ) ≤ x ∧ x ≤ (j : ℤ) := by
  rcases j with _ | _ | j
  · constructor <;> nlinarith
  · exact ⟨by by_contra _; nlinarith [show x ≤ -2 by omega],
      by by_contra _; nlinarith [show 2 ≤ x by omega]⟩
  · push_cast at h ⊢; constructor <;> nlinarith

lemma mem_eisensteinShellSet_iff {A : ℕ} {z : ZMod (eisensteinMod A)} {j : ℕ} {p : ℤ × ℤ} :
    p ∈ eisensteinShellSet A z j ↔ eisensteinForm p = (j : ℤ) ∧ eisensteinRes A p = z := by
  simp only [eisensteinShellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  rintro ⟨hform, -⟩; have h2 := two_mul_eisensteinForm p
  exact ⟨bounds_of_sq_le_two_mul (by nlinarith [sq_nonneg p.2, sq_nonneg (p.1 + p.2)]),
    bounds_of_sq_le_two_mul (by nlinarith [sq_nonneg p.1, sq_nonneg (p.1 + p.2)])⟩

lemma rot6_mem_shellSet {A : ℕ} {z : ZMod (eisensteinMod A)} {j : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ eisensteinShellSet A z j) :
    rot6 p ∈ eisensteinShellSet A (-(A : ZMod (eisensteinMod A)) * z) j := by
  rw [mem_eisensteinShellSet_iff] at hp ⊢
  exact ⟨(rot6_preserves_form p).trans hp.1, by rw [rot6_res_action, hp.2]⟩

theorem eisenstein_shell_invariant (A : ℕ) (z : ZMod (eisensteinMod A)) (j : ℕ) :
    eisensteinShellCount A (-(A : ZMod (eisensteinMod A)) * z) j = eisensteinShellCount A z j := by
  symm
  refine Finset.card_bij (fun p _ => rot6 p) (fun _ hp => rot6_mem_shellSet hp) ?_ ?_
  · intro p₁ _ p₂ _ h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [rot6] at h1 h2; exact Prod.ext (by omega) (by omega)
  · intro q hq
    refine ⟨(rot6^[5]) q, ?_, by simpa [Function.iterate_succ_apply'] using rot6_pow_six q⟩
    have h5 := rot6_mem_shellSet (rot6_mem_shellSet (rot6_mem_shellSet
      (rot6_mem_shellSet (rot6_mem_shellSet hq))))
    have hu6 : (-(A : ZMod (eisensteinMod A))) * (-(A : ZMod (eisensteinMod A)) *
        (-(A : ZMod (eisensteinMod A)) * (-(A : ZMod (eisensteinMod A)) *
        (-(A : ZMod (eisensteinMod A)) * (-(A : ZMod (eisensteinMod A)) * z))))) = z := by
      calc _ = (-(A : ZMod (eisensteinMod A))) ^ 6 * z := by ring
        _ = z := by rw [eisenstein_unit_pow_six, one_mul]
    rw [hu6] at h5; exact h5

theorem eisenstein_shell_neg_invariant (A : ℕ) (z : ZMod (eisensteinMod A)) (j : ℕ) :
    eisensteinShellCount A (-z) j = eisensteinShellCount A z j := by
  have hneg : -z = (-(A : ZMod (eisensteinMod A))) *
      (-(A : ZMod (eisensteinMod A)) * (-(A : ZMod (eisensteinMod A)) * z)) := by
    linear_combination -z * eisenstein_unit_pow_three A
  rw [hneg, eisenstein_shell_invariant, eisenstein_shell_invariant, eisenstein_shell_invariant]

/-! ### 4. Order-6 Orbit Decomposition & Exact Orbit Count -/

def eisensteinOrbit (A : ℕ) (z : ZMod (eisensteinMod A)) : Finset (ZMod (eisensteinMod A)) :=
  (Finset.range 6).image fun k => eisensteinUnit A ^ k * z
def eisensteinOrbitSet (A : ℕ) : Finset (Finset (ZMod (eisensteinMod A))) :=
  Finset.univ.image (eisensteinOrbit A)

lemma eisensteinOrbit_subset_of_mem {A : ℕ} {z w : ZMod (eisensteinMod A)}
    (hw : w ∈ eisensteinOrbit A z) : eisensteinOrbit A w ⊆ eisensteinOrbit A z := by
  rcases Finset.mem_image.mp hw with ⟨m, _, rfl⟩
  intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
  refine Finset.mem_image.mpr ⟨(k + m) % 6, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
  rw [← eisensteinUnit_pow_mod_six, pow_add, mul_assoc]

lemma eisensteinOrbit_eq_of_mem {A : ℕ} {z w : ZMod (eisensteinMod A)}
    (hw : w ∈ eisensteinOrbit A z) : eisensteinOrbit A w = eisensteinOrbit A z := by
  refine Finset.Subset.antisymm (eisensteinOrbit_subset_of_mem hw) (eisensteinOrbit_subset_of_mem ?_)
  rcases Finset.mem_image.mp hw with ⟨m, hm, rfl⟩
  have hm6 : m < 6 := Finset.mem_range.mp hm
  refine Finset.mem_image.mpr ⟨(6 - m) % 6, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
  rw [← eisensteinUnit_pow_mod_six, ← mul_assoc, ← pow_add, show 6 - m + m = 6 by omega,
    show eisensteinUnit A ^ 6 = 1 from eisenstein_unit_pow_six A, one_mul]

lemma two_dvd_mul_succ (A : ℕ) : 2 ∣ A * (A + 1) := by
  rcases Nat.even_or_odd A with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
lemma three_dvd_mul_succ {A : ℕ} (hA : A % 3 ≠ 1) : 3 ∣ A * (A + 1) := by
  rcases (by omega : A % 3 = 0 ∨ A % 3 = 2) with h0 | h2
  · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _
  · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
lemma mul_eq_zero_of_dvd_sub_one {A c : ℕ} (hd : c ∣ A * (A + 1))
    {z : ZMod (eisensteinMod A)} (hz : (c : ZMod (eisensteinMod A)) * z = 0) : z = 0 := by
  rcases hd with ⟨m, hm⟩
  have hB : ((c * m + 1 : ℕ) : ZMod (eisensteinMod A)) = 0 := by
    rw [show c * m + 1 = eisensteinMod A by dsimp [eisensteinMod]; linarith]
    exact ZMod.natCast_self _
  push_cast at hB; linear_combination -(m : ZMod (eisensteinMod A)) * hz + z * hB

lemma unit_pow_ne_one_mul {A : ℕ} (hA : A % 3 ≠ 1) {z : ZMod (eisensteinMod A)} (hz : z ≠ 0)
    {d : ℕ} (hd1 : 1 ≤ d) (hd5 : d ≤ 5) : eisensteinUnit A ^ d * z ≠ z := by
  have hrel := eisensteinUnit_rel A
  have hu3 : eisensteinUnit A ^ 3 = -1 := eisenstein_unit_pow_three A
  have hu6 : eisensteinUnit A ^ 6 = 1 := eisenstein_unit_pow_six A
  have h1 : eisensteinUnit A * z ≠ z := fun h => hz <| by
    linear_combination -eisensteinUnit A * h + z * hrel
  have h2 : eisensteinUnit A ^ 2 * z ≠ z := fun h => hz <|
    mul_eq_zero_of_dvd_sub_one (three_dvd_mul_succ hA) <| by
      push_cast; linear_combination -(eisensteinUnit A + 1) * h + (eisensteinUnit A + 2) * z * hrel
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) with rfl | rfl | rfl | rfl | rfl
  · simpa using h1
  · exact h2
  · exact fun h => hz (mul_eq_zero_of_dvd_sub_one (two_dvd_mul_succ A) (by
      push_cast; linear_combination -h + z * hu3))
  · exact fun h => h2 (by linear_combination -eisensteinUnit A ^ 2 * h + z * hu6)
  · exact fun h => h1 (by linear_combination -eisensteinUnit A * h + z * hu6)

theorem card_eisensteinOrbit_eq_six {A : ℕ} (hA : A % 3 ≠ 1) {z : ZMod (eisensteinMod A)}
    (hz : z ≠ 0) : (eisensteinOrbit A z).card = 6 := by
  have hinj : Set.InjOn (fun k => eisensteinUnit A ^ k * z) (Finset.range 6 : Set ℕ) := by
    intro i hi j hj hij
    have hi6 : i < 6 := Finset.mem_range.mp hi; have hj6 : j < 6 := Finset.mem_range.mp hj
    have hu6 : eisensteinUnit A ^ 6 = 1 := eisenstein_unit_pow_six A
    have hstep : ∀ a b : ℕ, a < b → b < 6 →
        eisensteinUnit A ^ a * z = eisensteinUnit A ^ b * z → False := fun a b hab hb6 heq => by
      apply unit_pow_ne_one_mul hA hz (d := b - a) (by omega) (by omega)
      calc eisensteinUnit A ^ (b - a) * z
          = eisensteinUnit A ^ (6 - a) * (eisensteinUnit A ^ b * z) := by
            rw [← mul_assoc, ← pow_add, show 6 - a + b = 6 + (b - a) by omega,
              pow_add, hu6, one_mul]
        _ = eisensteinUnit A ^ (6 - a) * (eisensteinUnit A ^ a * z) := by rw [heq]
        _ = z := by rw [← mul_assoc, ← pow_add, show 6 - a + a = 6 by omega, hu6, one_mul]
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (hstep i j hlt hj6)
    · exact heq
    · exact absurd hij.symm (hstep j i hgt hi6)
  rw [eisensteinOrbit, Finset.card_image_of_injOn hinj, Finset.card_range]

theorem six_dvd_eisensteinMod_sub_one {A : ℕ} (hA : A % 3 ≠ 1) : 6 ∣ eisensteinMod A - 1 := by
  rw [(Nat.add_sub_cancel (A ^ 2 + A) 1).trans (by ring : A ^ 2 + A = A * (A + 1))]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) (two_dvd_mul_succ A) (three_dvd_mul_succ hA)

theorem eisenstein_orbit_bound {A : ℕ} (hA : A % 3 ≠ 1) :
    (eisensteinOrbitSet A).card = (eisensteinMod A - 1) / 6 + 1 ∧
      (eisensteinOrbitSet A).card = (eisensteinMod A + 5) / 6 := by
  haveI : NeZero (eisensteinMod A) := ⟨(eisensteinMod_pos A).ne'⟩
  have hdisj : Set.PairwiseDisjoint
      (eisensteinOrbitSet A : Set (Finset (ZMod (eisensteinMod A)))) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    change Disjoint O₁ O₂; rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hO₁ with ⟨z₁, -, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨z₂, -, rfl⟩
    exact hne ((eisensteinOrbit_eq_of_mem hx1).symm.trans (eisensteinOrbit_eq_of_mem hx2))
  have hunion : (eisensteinOrbitSet A).biUnion id = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨eisensteinOrbit A x, Finset.mem_image_of_mem _ (Finset.mem_univ x),
      Finset.mem_image.mpr ⟨0, by decide, by simp⟩⟩
  have hsum : eisensteinMod A = ∑ O ∈ eisensteinOrbitSet A, O.card := by
    calc eisensteinMod A = (Finset.univ : Finset (ZMod (eisensteinMod A))).card := by
          rw [Finset.card_univ, ZMod.card]
      _ = ∑ O ∈ eisensteinOrbitSet A, O.card := by rw [← hunion, Finset.card_biUnion hdisj]; rfl
  have h0mem : eisensteinOrbit A 0 ∈ eisensteinOrbitSet A :=
    Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  have h0card : (eisensteinOrbit A 0).card = 1 := by
    rw [show eisensteinOrbit A 0 = {0} by
      ext x; simp only [eisensteinOrbit, Finset.mem_image, Finset.mem_range, mul_zero,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, by omega, h.symm⟩⟩]
    exact Finset.card_singleton 0
  have hrest : ∀ O ∈ (eisensteinOrbitSet A).erase (eisensteinOrbit A 0), O.card = 6 := by
    intro O hO; rcases Finset.mem_erase.mp hO with ⟨hne, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨z, -, rfl⟩
    exact card_eisensteinOrbit_eq_six hA fun hz0 => hne (by rw [hz0])
  have hsplit := Finset.add_sum_erase (eisensteinOrbitSet A) Finset.card h0mem
  rw [← hsum, h0card, Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem h0mem] at hsplit
  have hpos : 1 ≤ (eisensteinOrbitSet A).card := Finset.one_le_card.mpr ⟨_, h0mem⟩
  omega

theorem eisenstein_orbit_bound_of_prime {A : ℕ} (hA : 2 ≤ A)
    (hprime : Nat.Prime (eisensteinMod A)) :
    (eisensteinOrbitSet A).card = (eisensteinMod A + 5) / 6 := by
  have hmod : A % 3 ≠ 1 := by
    intro h1; set q := A / 3; have hA3 : A = 3 * q + 1 := by omega
    have h3dvd : 3 ∣ eisensteinMod A :=
      ⟨3 * q ^ 2 + 3 * q + 1, by dsimp [eisensteinMod]; rw [hA3]; ring⟩
    rcases hprime.eq_one_or_self_of_dvd 3 h3dvd with h | h
    · omega
    · dsimp [eisensteinMod] at h; nlinarith
  exact (eisenstein_orbit_bound hmod).2

/-! ### 5. Exact 48× & 9/4 Sturm Tightening Ratios -/

theorem eisenstein_sturm_48x {d B : ℝ} (hd : 0 < d) (hB : 0 < B) :
    ((4 / 3 : ℝ) * d * B ^ 2) / ((1 / 36 : ℝ) * d * B ^ 2) = 48 ∧
      ((1 / 16 : ℝ) * d * B ^ 2) / ((1 / 36 : ℝ) * d * B ^ 2) = 9 / 4 := by
  have hd' : d ≠ 0 := hd.ne'; have hB' : B ≠ 0 := hB.ne'
  constructor <;> field_simp <;> ring

end LHalf2CompactV2.EisensteinSymmetry
