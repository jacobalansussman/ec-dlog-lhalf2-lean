import Sqrt12.ModularShell
import Sqrt12.ShellWeightPT

/-!
# Single-Level and `g`-Level Shell Weights (Kiltz Section 2.1, Eq. 2.2)

Helper module for `LHalf2.BoxPartition` connecting `Sqrt12.ModularShell` and
`Sqrt12.ShellWeightPT.computeShellWeights` to the `g`-level carry-and-divide
shell-weight identity (`sum_tupleWeight_mod_B_pow`).
-/

namespace LHalf2.BoxPartition

open Sqrt12.ModularShell Sqrt12.ShellWeightPT Sqrt12.Theta

noncomputable section

def levelRadius {d : ℕ} (vw : (Fin d → ℤ) × (Fin d → ℤ)) : ℕ :=
  ∑ i : Fin d, ((vw.1 i).natAbs ^ 2 + (vw.2 i).natAbs ^ 2)

def levelBall (A d : ℕ) : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
  (shellBox d (shellCutoff A d)).filter fun vw => levelRadius vw ≤ shellCutoff A d

def levelDen (A d : ℕ) : ℕ := (computeShellWeights A d).1

def levelWeight (A d : ℕ) (vw : (Fin d → ℤ) × (Fin d → ℤ)) : ℤ :=
  (computeShellWeights A d).2[levelRadius vw]!

def ratShellWeight (A d r : ℕ) : ℚ :=
  ((computeShellWeights A d).2[r]! : ℚ) / (levelDen A d : ℚ)

def digitExpansion (A : ℕ) {d g : ℕ}
    (vw : Fin g → (Fin d → ℤ) × (Fin d → ℤ)) (i : Fin d) : ℤ :=
  ∑ ν : Fin g, ((A ^ 2 + 1 : ℕ) : ℤ) ^ ν.val * ((vw ν).1 i + (A : ℤ) * (vw ν).2 i)

def fullDigit (A : ℕ) {d g : ℕ}
    (vw : Fin g → (Fin d → ℤ) × (Fin d → ℤ)) (z : Fin d → ℤ) (i : Fin d) : ℤ :=
  digitExpansion A vw i + (((A ^ 2 + 1) ^ g : ℕ) : ℤ) * z i

def levelBallPow (A d g : ℕ) : Finset (Fin g → (Fin d → ℤ) × (Fin d → ℤ)) :=
  Fintype.piFinset fun _ => levelBall A d

def totalDen (A d g : ℕ) : ℕ := (levelDen A d) ^ g

def tupleWeight (A d : ℕ) {g : ℕ} (vw : Fin g → (Fin d → ℤ) × (Fin d → ℤ)) : ℤ :=
  ∏ ν : Fin g, levelWeight A d (vw ν)

lemma levelRadius_cast {d : ℕ} (vw : (Fin d → ℤ) × (Fin d → ℤ)) :
    (levelRadius vw : ℤ) = ∑ i : Fin d, (vw.1 i ^ 2 + vw.2 i ^ 2) := by
  simp [levelRadius]

lemma mem_levelBall_iff (A d : ℕ) (vw : (Fin d → ℤ) × (Fin d → ℤ)) :
    vw ∈ levelBall A d ↔ levelRadius vw ≤ shellCutoff A d := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  have hcoord : ∀ f : Fin d → ℤ, (∀ i, (f i).natAbs ^ 2 ≤ shellCutoff A d) →
      f ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-(shellCutoff A d : ℤ)) (shellCutoff A d : ℤ) := by
    intro f hf
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have h1 : (f i).natAbs ≤ (f i).natAbs ^ 2 := by nlinarith
    have h2 : |f i| ≤ (shellCutoff A d : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast h1.trans (hf i)
    exact abs_le.mp h2
  refine Finset.mem_product.mpr ⟨hcoord vw.1 fun i => ?_, hcoord vw.2 fun i => ?_⟩
  · exact (Nat.le_add_right _ _).trans
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h)
  · exact (Nat.le_add_left _ _).trans
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h)

theorem tupleWeight_eq_totalDen_mul_prod_rat (A d g : ℕ)
    (vw : Fin g → (Fin d → ℤ) × (Fin d → ℤ)) :
    (totalDen A d g : ℚ) * ∏ ν : Fin g, ratShellWeight A d (levelRadius (vw ν)) =
      (tupleWeight A d vw : ℚ) := by
  have hD : (levelDen A d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (computeShellWeights_den_pos A d).ne'
  simp only [ratShellWeight, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, totalDen, Nat.cast_pow, tupleWeight, levelWeight, Int.cast_prod]
  exact mul_div_cancel₀ _ (pow_ne_zero g hD)

theorem sum_levelBall_filter_residue (A d : ℕ) (z : Fin d → ZMod (A ^ 2 + 1)) :
    ∑ vw ∈ (levelBall A d).filter (fun vw =>
        ∀ i : Fin d, ((vw.1 i + (A : ℤ) * vw.2 i : ℤ) : ZMod (A ^ 2 + 1)) = z i),
      levelWeight A d vw = (levelDen A d : ℤ) := by
  classical
  set H := shellCutoff A d
  have hpart :
      ∑ vw ∈ (levelBall A d).filter (fun vw =>
          ∀ i : Fin d, ((vw.1 i + (A : ℤ) * vw.2 i : ℤ) : ZMod (A ^ 2 + 1)) = z i),
        levelWeight A d vw =
      ∑ j : Fin (H + 1), (computeShellWeights A d).2[j.val]! * ((shellSet A d z j.val).card : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun vw => (⟨min (levelRadius vw) H, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (H + 1)))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfib : ((levelBall A d).filter (fun vw =>
        ∀ i : Fin d, ((vw.1 i + (A : ℤ) * vw.2 i : ℤ) : ZMod (A ^ 2 + 1)) = z i)).filter
          (fun vw => (⟨min (levelRadius vw) H, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (H + 1)) = j) =
        shellSet A d z j.val := by
      ext vw
      simp only [Finset.mem_filter, mem_levelBall_iff, mem_shellSet_iff, ← levelRadius_cast,
        Fin.ext_iff, Nat.cast_inj]
      exact ⟨fun ⟨⟨hr, hres⟩, hmin⟩ => ⟨hres, by rw [Nat.min_eq_left hr] at hmin; exact hmin⟩,
        fun ⟨hres, hr⟩ => ⟨⟨hr ▸ Nat.lt_succ_iff.mp j.isLt, hres⟩, by rw [hr, Nat.min_eq_left (Nat.lt_succ_iff.mp j.isLt)]⟩⟩
    have hconst : ∑ vw ∈ shellSet A d z j.val, levelWeight A d vw =
        ∑ _vw ∈ shellSet A d z j.val, (computeShellWeights A d).2[j.val]! :=
      Finset.sum_congr rfl fun vw hvw => by
        have hr := ((mem_shellSet_iff A d z j.val vw).mp hvw).2
        rw [← levelRadius_cast, Nat.cast_inj] at hr
        simp [levelWeight, hr]
    rw [hfib, hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hpart]
  have hq : ((∑ j : Fin (H + 1), (computeShellWeights A d).2[j.val]! * ((shellSet A d z j.val).card : ℤ) : ℤ) : ℚ) =
      ((levelDen A d : ℤ) : ℚ) := by
    simpa [shellCount, shellCountNat, levelDen] using computeShellWeights_correct A d z
  exact_mod_cast hq

private lemma digitExpansion_succ (A d g : ℕ)
    (vw : Fin (g + 1) → (Fin d → ℤ) × (Fin d → ℤ)) (i : Fin d) :
    digitExpansion A vw i =
      ((vw 0).1 i + (A : ℤ) * (vw 0).2 i) +
      ((A ^ 2 + 1 : ℕ) : ℤ) * digitExpansion A (fun ν => vw ν.succ) i := by
  rw [digitExpansion, Fin.sum_univ_succ, digitExpansion, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc]

theorem sum_tupleWeight_mod_B_pow (A d g : ℕ) (y : Fin d → ℤ) :
    ∑ vw ∈ (levelBallPow A d g).filter (fun vw =>
        ∀ i : Fin d, (((A ^ 2 + 1) ^ g : ℕ) : ℤ) ∣ (y i - digitExpansion A vw i)),
      tupleWeight A d vw = (totalDen A d g : ℤ) := by
  classical
  induction g generalizing y with
  | zero =>
    have hsub : (levelBallPow A d 0).filter (fun vw =>
        ∀ i : Fin d, (((A ^ 2 + 1) ^ 0 : ℕ) : ℤ) ∣ (y i - digitExpansion A vw i)) = {Fin.elim0} := by
      ext vw
      simp only [Finset.mem_filter, Finset.mem_singleton, levelBallPow, Fintype.mem_piFinset]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨fun i => Fin.elim0 i, fun _ => by simp⟩⟩
    rw [hsub]; simp [tupleWeight, totalDen]
  | succ g ih =>
    set B : ℤ := ((A ^ 2 + 1 : ℕ) : ℤ)
    have hBpos : 0 < B := by positivity
    have hBpow : (((A ^ 2 + 1) ^ (g + 1) : ℕ) : ℤ) = B * (((A ^ 2 + 1) ^ g : ℕ) : ℤ) := by
      rw [pow_succ', Nat.cast_mul]
    let nextY (vw0 : (Fin d → ℤ) × (Fin d → ℤ)) : Fin d → ℤ :=
      fun i => (y i - (vw0.1 i + (A : ℤ) * vw0.2 i)) / B
    let S0 := (levelBall A d).filter fun vw0 =>
      ∀ i : Fin d, ((vw0.1 i + (A : ℤ) * vw0.2 i : ℤ) : ZMod (A ^ 2 + 1)) = (y i : ZMod (A ^ 2 + 1))
    let S1 (vw0 : (Fin d → ℤ) × (Fin d → ℤ)) := (levelBallPow A d g).filter fun vw' =>
      ∀ i : Fin d, (((A ^ 2 + 1) ^ g : ℕ) : ℤ) ∣ (nextY vw0 i - digitExpansion A vw' i)
    have hbij :
        ∑ vw ∈ (levelBallPow A d (g + 1)).filter (fun vw =>
            ∀ i : Fin d, (((A ^ 2 + 1) ^ (g + 1) : ℕ) : ℤ) ∣ (y i - digitExpansion A vw i)),
          tupleWeight A d vw =
        ∑ p ∈ S0.sigma S1, levelWeight A d p.1 * tupleWeight A d p.2 := by
      refine Finset.sum_bij (fun vw _ => ⟨vw 0, fun ν => vw ν.succ⟩) ?_ ?_ ?_ ?_
      · intro vw hvw
        obtain ⟨hball, hdvd⟩ := Finset.mem_filter.mp hvw
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨(Fintype.mem_piFinset.mp hball) 0, fun i => ?_⟩,
          Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun ν => (Fintype.mem_piFinset.mp hball) ν.succ, fun i => ?_⟩⟩
        · obtain ⟨q, hq⟩ := hdvd i
          rw [digitExpansion_succ, hBpow] at hq
          have hB1 : B ∣ ((vw 0).1 i + (A : ℤ) * (vw 0).2 i - y i) :=
            ⟨-((((A ^ 2 + 1) ^ g : ℕ) : ℤ) * q + digitExpansion A (fun ν => vw ν.succ) i),
              by linarith only [hq]⟩
          rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact hB1
        · obtain ⟨q, hq⟩ := hdvd i
          rw [digitExpansion_succ, hBpow] at hq
          have hdiv_eq : y i - ((vw 0).1 i + (A : ℤ) * (vw 0).2 i) =
              B * (digitExpansion A (fun ν => vw ν.succ) i + (((A ^ 2 + 1) ^ g : ℕ) : ℤ) * q) := by
            linarith only [hq]
          exact ⟨q, by simp only [nextY, hdiv_eq, Int.mul_ediv_cancel_left _ hBpos.ne']; ring⟩
      · intro a _ b _ hEq
        funext ν
        refine Fin.cases (congrArg Sigma.fst hEq) (fun k => ?_) ν
        exact congrFun (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2) k
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hball1, hmod⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hball2, hdvd⟩ := Finset.mem_filter.mp hp2
        let vw : Fin (g + 1) → (Fin d → ℤ) × (Fin d → ℤ) := Fin.cons p.1 p.2
        refine ⟨vw, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun ν =>
          Fin.cases hball1 (fun k => (Fintype.mem_piFinset.mp hball2) k) ν, fun i => ?_⟩,
          Sigma.ext rfl (heq_of_eq (by funext k; rfl))⟩
        have hB_dvd : B ∣ (y i - (p.1.1 i + (A : ℤ) * p.1.2 i)) := by
          have := sub_eq_zero.mpr (hmod i).symm
          rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
          exact this
        obtain ⟨q, hq⟩ := hdvd i
        have hmul : B * nextY p.1 i = y i - (p.1.1 i + (A : ℤ) * p.1.2 i) := Int.mul_ediv_cancel' hB_dvd
        have hqB : B * (nextY p.1 i - digitExpansion A p.2 i) =
            B * (((A ^ 2 + 1) ^ g : ℕ) : ℤ) * q := by rw [hq, mul_assoc]
        rw [digitExpansion_succ, hBpow]
        have h0 : vw 0 = p.1 := rfl
        have htail : (fun ν : Fin g => vw ν.succ) = p.2 := by funext k; rfl
        rw [h0, htail]
        refine ⟨q, ?_⟩
        change y i - (p.1.1 i + (A : ℤ) * p.1.2 i + B * digitExpansion A p.2 i) =
          B * (((A ^ 2 + 1) ^ g : ℕ) : ℤ) * q
        linarith only [hmul, hqB]
      · intro vw _
        rw [tupleWeight, tupleWeight, Fin.prod_univ_succ]
    rw [hbij, Finset.sum_sigma]
    have hinner : ∀ vw0, ∑ vw' ∈ S1 vw0, levelWeight A d vw0 * tupleWeight A d vw' =
        levelWeight A d vw0 * (totalDen A d g : ℤ) := fun vw0 => by
      rw [← Finset.mul_sum]; exact congrArg (levelWeight A d vw0 * ·) (ih (nextY vw0))
    simp_rw [hinner]
    rw [← Finset.sum_mul, sum_levelBall_filter_residue, totalDen, totalDen, pow_succ', Nat.cast_mul]

end

end LHalf2.BoxPartition
