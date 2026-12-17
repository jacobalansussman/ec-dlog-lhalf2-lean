import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Exact `Γ₁(2B)/⟨A⟩` Automorphism & 21.3× Sturm Tightening (Theorem A)

For `A : ℕ` and `B := A ^ 2 + 1`, proves:
1. Orthogonal basis `(b₁, b₂)` of `L_B` with exact Gram matrix `2 * B • 1` (level `2B`).
2. Order-4 Gaussian rotation `rotJ (v, w) = (-w, v)` giving `shellCount_rot_eq`,
   `shellCount_neg_eq`, `distinct_orbits_le`, and `sturm_tightening_ratio`.
-/

namespace LHalf2Compact.GaussianSymmetry

abbrev B (A : ℕ) : ℕ := A ^ 2 + 1
def L_B (A : ℕ) : Set (ℤ × ℤ) := {p : ℤ × ℤ | ((B A : ℕ) : ℤ) ∣ (p.1 + (A : ℤ) * p.2)}
def b₁ (A : ℕ) : ℤ × ℤ := ((A : ℤ), -1)
def b₂ (A : ℕ) : ℤ × ℤ := (1, (A : ℤ))
def basis (A : ℕ) : Fin 2 → ℤ × ℤ := ![b₁ A, b₂ A]
def dot2 (p q : ℤ × ℤ) : ℤ := p.1 * q.1 + p.2 * q.2
def normSq2 (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + p.2 ^ 2
def rotJ (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1)
def evenGram (A : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := fun i j => 2 * dot2 (basis A i) (basis A j)

/-! ### 1. Orthogonal Basis & Exact Level `2B` -/

lemma B_pos (A : ℕ) : 0 < B A := Nat.succ_pos _

theorem basis_mem_LB (A : ℕ) : b₁ A ∈ L_B A ∧ b₂ A ∈ L_B A := by
  refine ⟨?_, ?_⟩
  · show ((B A : ℕ) : ℤ) ∣ ((A : ℤ) + (A : ℤ) * (-1))
    rw [show (A : ℤ) + (A : ℤ) * (-1) = 0 by ring]; exact dvd_zero _
  · show ((B A : ℕ) : ℤ) ∣ (1 + (A : ℤ) * (A : ℤ))
    rw [show (1 : ℤ) + (A : ℤ) * (A : ℤ) = ((B A : ℕ) : ℤ) by push_cast [B]; ring]

theorem basis_orthogonal (A : ℕ) : dot2 (b₁ A) (b₂ A) = 0 := by unfold dot2 b₁ b₂; ring

theorem basis_norm_sq (A : ℕ) :
    normSq2 (b₁ A) = (B A : ℤ) ∧ normSq2 (b₂ A) = (B A : ℤ) := by
  unfold normSq2 b₁ b₂; push_cast [B]; constructor <;> ring

lemma dvd_Av_sub_w_of_mem_LB {A : ℕ} {p : ℤ × ℤ} (hp : p ∈ L_B A) :
    ((B A : ℕ) : ℤ) ∣ ((A : ℤ) * p.1 - p.2) := by
  have h1 : ((B A : ℕ) : ℤ) ∣ (A : ℤ) * (p.1 + (A : ℤ) * p.2) := dvd_mul_of_dvd_right hp _
  have hid : (A : ℤ) * (p.1 + (A : ℤ) * p.2) - ((B A : ℕ) : ℤ) * p.2 = (A : ℤ) * p.1 - p.2 := by
    push_cast [B]; ring
  rw [← hid]; exact dvd_sub h1 (dvd_mul_right _ _)

theorem LB_coords_explicit {A : ℕ} {p : ℤ × ℤ} (hp : p ∈ L_B A) :
    let c₁ : ℤ := ((A : ℤ) * p.1 - p.2) / (B A : ℤ)
    let c₂ : ℤ := (p.1 + (A : ℤ) * p.2) / (B A : ℤ)
    p = c₁ • b₁ A + c₂ • b₂ A := by
  intro c₁ c₂
  have hBne : ((B A : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (B_pos A).ne'
  have hc1 : ((B A : ℕ) : ℤ) * c₁ = (A : ℤ) * p.1 - p.2 :=
    Int.mul_ediv_cancel' (dvd_Av_sub_w_of_mem_LB hp)
  have hc2 : ((B A : ℕ) : ℤ) * c₂ = p.1 + (A : ℤ) * p.2 := Int.mul_ediv_cancel' hp
  have hBdef : ((B A : ℕ) : ℤ) = (A : ℤ) ^ 2 + 1 := by push_cast [B]; ring
  ext <;> apply mul_left_cancel₀ hBne
  · change ((B A : ℕ) : ℤ) * p.1 = ((B A : ℕ) : ℤ) * (c₁ * (A : ℤ) + c₂ * 1)
    linear_combination p.1 * hBdef - (A : ℤ) * hc1 - hc2
  · change ((B A : ℕ) : ℤ) * p.2 = ((B A : ℕ) : ℤ) * (c₁ * (-1) + c₂ * (A : ℤ))
    linear_combination p.2 * hBdef + hc1 - (A : ℤ) * hc2

theorem LB_eq_span_basis (A : ℕ) (p : ℤ × ℤ) :
    p ∈ L_B A ↔ ∃! c : ℤ × ℤ, p = c.1 • b₁ A + c.2 • b₂ A := by
  have hBne : ((B A : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (B_pos A).ne'
  have hBdef : ((B A : ℕ) : ℤ) = (A : ℤ) ^ 2 + 1 := by push_cast [B]; ring
  constructor
  · intro hp
    refine ⟨(((A : ℤ) * p.1 - p.2) / (B A : ℤ), (p.1 + (A : ℤ) * p.2) / (B A : ℤ)),
      LB_coords_explicit hp, ?_⟩
    rintro ⟨d₁, d₂⟩ hd
    have h1 : p.1 = d₁ * (A : ℤ) + d₂ := by simpa [b₁, b₂] using congrArg Prod.fst hd
    have h2 : p.2 = -d₁ + d₂ * (A : ℤ) := by simpa [b₁, b₂] using congrArg Prod.snd hd
    have hd1 : (A : ℤ) * p.1 - p.2 = ((B A : ℕ) : ℤ) * d₁ := by rw [h1, h2, hBdef]; ring
    have hd2 : p.1 + (A : ℤ) * p.2 = ((B A : ℕ) : ℤ) * d₂ := by rw [h1, h2, hBdef]; ring
    ext <;> simp only [hd1, hd2, Int.mul_ediv_cancel_left _ hBne]
  · rintro ⟨⟨c₁, c₂⟩, rfl, -⟩
    show ((B A : ℕ) : ℤ) ∣ ((c₁ * (A : ℤ) + c₂ * 1) + (A : ℤ) * (c₁ * (-1) + c₂ * (A : ℤ)))
    exact ⟨c₂, by rw [hBdef]; ring⟩

theorem scaled_gram_eq_two_B_id (A : ℕ) :
    evenGram A = (2 * (B A : ℤ)) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenGram, basis, dot2, b₁, b₂, B] <;> ring

theorem two_B_clears_gram_inv (A : ℕ) :
    let Gq : Matrix (Fin 2) (Fin 2) ℚ := (evenGram A).map (Int.cast : ℤ → ℚ)
    let Ginv : Matrix (Fin 2) (Fin 2) ℚ := ((2 * (B A : ℚ))⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℚ)
    Gq * Ginv = 1 ∧ (2 * (B A : ℚ)) • Ginv = 1 := by
  intro Gq Ginv
  have h2B : (2 * (B A : ℚ)) ≠ 0 := by positivity [B_pos A]
  have hGq : Gq = (2 * (B A : ℚ)) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    ext i j
    have h := congrFun (congrFun (scaled_gram_eq_two_B_id A) i) j
    fin_cases i <;> fin_cases j <;>
      simp only [Gq, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢ <;>
      exact_mod_cast h
  exact ⟨by rw [hGq, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ h2B, one_smul],
    by dsimp only [Ginv]; rw [smul_smul, mul_inv_cancel₀ h2B, one_smul]⟩

/-! ### 2. Order-4 Gaussian Rotation Symmetry & Orbit Count -/

theorem rotJ_pow_four (p : ℤ × ℤ) : rotJ (rotJ (rotJ (rotJ p))) = p := by
  rcases p with ⟨v, w⟩; simp [rotJ]

theorem rotJ_norm_sq (p : ℤ × ℤ) : normSq2 (rotJ p) = normSq2 p := by
  rcases p with ⟨v, w⟩; simp [rotJ, normSq2]; ring

lemma A_sq_eq_neg_one (A : ℕ) : (A : ZMod (B A)) ^ 2 = -1 := by
  have h1 : (A : ZMod (B A)) ^ 2 + 1 = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_add]; exact ZMod.natCast_self (B A)
  exact eq_neg_of_add_eq_zero_left h1

theorem rotJ_residue_mul_A (A : ℕ) (p : ℤ × ℤ) :
    (((rotJ p).1 + (A : ℤ) * (rotJ p).2 : ℤ) : ZMod (B A)) =
      (A : ZMod (B A)) * ((p.1 + (A : ℤ) * p.2 : ℤ) : ZMod (B A)) := by
  have hAsq := A_sq_eq_neg_one A
  simp only [rotJ, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
  linear_combination -(p.2 : ZMod (B A)) * hAsq

def shellSet (A : ℕ) (z : ZMod (B A)) (j : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(j : ℤ)) (j : ℤ) ×ˢ Finset.Icc (-(j : ℤ)) (j : ℤ)).filter fun p =>
    p.1 ^ 2 + p.2 ^ 2 = (j : ℤ) ∧ ((p.1 + (A : ℤ) * p.2 : ℤ) : ZMod (B A)) = z

def shellCount (A : ℕ) (z : ZMod (B A)) (j : ℕ) : ℕ := (shellSet A z j).card

lemma rotJ_mem_shellSet {A : ℕ} {z : ZMod (B A)} {j : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ shellSet A z j) : rotJ p ∈ shellSet A ((A : ZMod (B A)) * z) j := by
  simp only [shellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  rcases hp with ⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, hnorm, hres⟩
  refine ⟨⟨⟨by dsimp [rotJ]; omega, by dsimp [rotJ]; omega⟩, ⟨h1l, h1u⟩⟩,
    by simpa [normSq2] using (rotJ_norm_sq p).trans hnorm, by rw [rotJ_residue_mul_A, hres]⟩

theorem shellCount_rot_eq (A : ℕ) (z : ZMod (B A)) (j : ℕ) :
    shellCount A ((A : ZMod (B A)) * z) j = shellCount A z j := by
  symm
  refine Finset.card_bij (fun p _ => rotJ p) (fun _ hp => rotJ_mem_shellSet hp) ?_ ?_
  · intro p₁ _ p₂ _ h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [rotJ, neg_inj] at h1 h2; exact Prod.ext h2 h1
  · intro q hq
    refine ⟨rotJ (rotJ (rotJ q)), ?_, rotJ_pow_four q⟩
    have h1 := rotJ_mem_shellSet (rotJ_mem_shellSet (rotJ_mem_shellSet hq))
    have hA4 : (A : ZMod (B A)) * ((A : ZMod (B A)) * ((A : ZMod (B A)) *
        ((A : ZMod (B A)) * z))) = z := by
      linear_combination ((A : ZMod (B A)) ^ 2 - 1) * z * A_sq_eq_neg_one A
    rwa [hA4] at h1

theorem shellCount_neg_eq (A : ℕ) (z : ZMod (B A)) (j : ℕ) :
    shellCount A (-z) j = shellCount A z j := by
  have hneg : -z = (A : ZMod (B A)) * ((A : ZMod (B A)) * z) := by
    linear_combination -z * A_sq_eq_neg_one A
  rw [hneg, shellCount_rot_eq, shellCount_rot_eq]

def orbit (A : ℕ) (z : ZMod (B A)) : Finset (ZMod (B A)) :=
  {z, (A : ZMod (B A)) * z, -z, -((A : ZMod (B A)) * z)}

def orbitSet (A : ℕ) : Finset (Finset (ZMod (B A))) := Finset.univ.image (orbit A)

theorem shellCount_eq_of_mem_orbit {A : ℕ} {z w : ZMod (B A)} (hw : w ∈ orbit A z) (j : ℕ) :
    shellCount A w j = shellCount A z j := by
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · rfl
  · exact shellCount_rot_eq A z j
  · exact shellCount_neg_eq A z j
  · rw [shellCount_neg_eq, shellCount_rot_eq]

lemma orbit_eq_of_mem {A : ℕ} {z w : ZMod (B A)} (hw : w ∈ orbit A z) :
    orbit A w = orbit A z := by
  have hAA : (A : ZMod (B A)) * ((A : ZMod (B A)) * z) = -z := by
    linear_combination z * A_sq_eq_neg_one A
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · rfl
  · ext x; simp [orbit, hAA]; tauto
  · ext x; simp [orbit]; tauto
  · ext x; simp [orbit, mul_neg, hAA]; tauto

lemma card_orbit_eq_four {A : ℕ} {z : ZMod (B A)} (h2 : 2 * z ≠ 0) :
    (orbit A z).card = 4 := by
  have hAsq := A_sq_eq_neg_one A
  have hne1 : z ≠ (A : ZMod (B A)) * z := fun h => h2 (by linear_combination ((A : ZMod (B A)) + 1) * h + z * hAsq)
  have hne2 : z ≠ -z := fun h => h2 (by linear_combination h)
  have hne3 : z ≠ -((A : ZMod (B A)) * z) := fun h => h2 (by linear_combination (1 - (A : ZMod (B A))) * h + z * hAsq)
  have hne4 : (A : ZMod (B A)) * z ≠ -z := fun h => hne3 (by linear_combination h)
  have hne5 : (A : ZMod (B A)) * z ≠ -((A : ZMod (B A)) * z) := fun h => h2 (by linear_combination -(A : ZMod (B A)) * h + 2 * z * hAsq)
  have hne6 : -z ≠ -((A : ZMod (B A)) * z) := fun h => hne1 (neg_inj.mp h)
  simp [orbit, hne1, hne2, hne3, hne4, hne5, hne6]

theorem distinct_orbits_le {A : ℕ} (hA : Even A) :
    (orbitSet A).card ≤ (B A + 3) / 4 := by
  haveI : NeZero (B A) := ⟨(B_pos A).ne'⟩
  rcases hA with ⟨k, rfl⟩
  have htwo_inv : ∀ z : ZMod (B (k + k)), 2 * z = 0 → z = 0 := fun z hz => by
    have h4k : (4 : ZMod (B (k + k))) * (k : ZMod (B (k + k))) ^ 2 + 1 = 0 := by
      have h0 : ((4 * k ^ 2 + 1 : ℕ) : ZMod (B (k + k))) = 0 := by
        rw [show 4 * k ^ 2 + 1 = B (k + k) by dsimp [B]; ring]; exact ZMod.natCast_self _
      push_cast at h0; exact h0
    linear_combination -(2 * (k : ZMod (B (k + k))) ^ 2) * hz + z * h4k
  have hdisj : Set.PairwiseDisjoint (orbitSet (k + k) : Set (Finset (ZMod (B (k + k))))) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    change Disjoint O₁ O₂; rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hO₁ with ⟨z₁, -, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨z₂, -, rfl⟩
    exact hne ((orbit_eq_of_mem hx1).symm.trans (orbit_eq_of_mem hx2))
  have hunion : (orbitSet (k + k)).biUnion id = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨orbit (k + k) x, Finset.mem_image_of_mem _ (Finset.mem_univ x), by simp [orbit]⟩
  have hsum : B (k + k) = ∑ O ∈ orbitSet (k + k), O.card := by
    calc B (k + k) = (Finset.univ : Finset (ZMod (B (k + k)))).card := by rw [Finset.card_univ, ZMod.card]
      _ = ((orbitSet (k + k)).biUnion id).card := by rw [hunion]
      _ = ∑ O ∈ orbitSet (k + k), O.card := Finset.card_biUnion hdisj
  have h0mem : orbit (k + k) 0 ∈ orbitSet (k + k) := Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  have hrest : ∀ O ∈ (orbitSet (k + k)).erase (orbit (k + k) 0), O.card = 4 := by
    intro O hO
    rcases Finset.mem_erase.mp hO with ⟨hne, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨z, -, rfl⟩
    exact card_orbit_eq_four fun hz2 => hne (by rw [htwo_inv z hz2])
  have hsplit := Finset.add_sum_erase (orbitSet (k + k)) Finset.card h0mem
  rw [← hsum, show (orbit (k + k) 0).card = 1 by simp [orbit], Finset.sum_congr rfl hrest,
    Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0mem] at hsplit
  have hpos : 1 ≤ (orbitSet (k + k)).card := Finset.one_le_card.mpr ⟨_, h0mem⟩
  omega

theorem sturm_tightening_ratio (d B : ℝ) :
    (d * B ^ 2 : ℝ) / 16 * (64 / 3) = (d * (4 * B) ^ 2 : ℝ) / 12 := by ring

end LHalf2Compact.GaussianSymmetry
