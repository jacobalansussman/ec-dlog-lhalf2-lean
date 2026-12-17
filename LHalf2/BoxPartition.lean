import LHalf2.RadixBox
import LHalf2.ShellExpansion

/-!
# Radix-`Y` Box Partition & Redundant Shell Expansion (Kiltz Section 2.1, Eq. 2.2–2.3)

Composes `LHalf2.RadixBox` (`boxPartition_sum_eq`) and `LHalf2.ShellExpansion`
(`sum_tupleWeight_mod_B_pow`) with the top-carry ball bound (`top_z_mem_topBall`)
to establish Eq. (2.2)–(2.3): `sum_validTuples_eq_totalDen`,
`redundant_expansion_sum_zsmul`, and `redundant_expansion_sum`.
-/

namespace LHalf2.BoxPartition

open Sqrt12.ModularShell Sqrt12.ShellWeightPT Sqrt12.Theta

noncomputable section

def topRadius (A d : ℕ) : ℕ :=
  1 + ((1 + A) * Nat.sqrt (shellCutoff A d) + (A ^ 2 - 1)) / A ^ 2

def topBall (A d : ℕ) : Finset (Fin d → ℤ) :=
  let R := d * topRadius A d ^ 2
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ)).filter fun z =>
    ∑ i : Fin d, (z i) ^ 2 ≤ (R : ℤ)

def validTuples (A d g : ℕ) :
    Finset ((Fin g → (Fin d → ℤ) × (Fin d → ℤ)) × (Fin d → ℤ)) :=
  levelBallPow A d g ×ˢ topBall A d

abbrev inBox (A d g ℓ : ℕ) (pos : Fin d)
    (w : (Fin g → (Fin d → ℤ) × (Fin d → ℤ)) × (Fin d → ℤ)) : Prop :=
  ∀ i : Fin d, 0 ≤ fullDigit A w.1 w.2 i ∧
    (fullDigit A w.1 w.2 i).toNat ∈ boxInterval ((A ^ 2 + 1) ^ g) d ℓ pos i

def tupleIndex (A : ℕ) {d g : ℕ}
    (w : (Fin g → (Fin d → ℤ) × (Fin d → ℤ)) × (Fin d → ℤ)) : ℕ :=
  evalRadix ((A ^ 2 + 1) ^ g) fun i => (fullDigit A w.1 w.2 i).toNat

private lemma geom_sum_B (A g : ℕ) :
    1 + A ^ 2 * ∑ ν : Fin g, (A ^ 2 + 1) ^ ν.val = (A ^ 2 + 1) ^ g := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Fin.sum_univ_castSucc, mul_add, ← add_assoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]
    ring

private lemma top_z_mem_topBall {A d g : ℕ} (hA : 1 ≤ A)
    {vw : Fin g → (Fin d → ℤ) × (Fin d → ℤ)} (hvw : vw ∈ levelBallPow A d g)
    {y : Fin d → ℕ} (hy : ∀ i : Fin d, y i < (A ^ 2 + 1) ^ g)
    {z : Fin d → ℤ} (hz : ∀ i : Fin d, fullDigit A vw z i = (y i : ℤ)) :
    z ∈ topBall A d := by
  have hA2 : 1 ≤ A ^ 2 := by nlinarith
  set M := (1 + A) * Nat.sqrt (shellCutoff A d)
  set q := (M + (A ^ 2 - 1)) / A ^ 2
  have hMq : M ≤ q * A ^ 2 := by
    have h1 : A ^ 2 * q + (M + (A ^ 2 - 1)) % A ^ 2 = M + (A ^ 2 - 1) :=
      Nat.div_add_mod (M + (A ^ 2 - 1)) (A ^ 2)
    have h2 : (M + (A ^ 2 - 1)) % A ^ 2 < A ^ 2 := Nat.mod_lt _ (by omega : 0 < A ^ 2)
    have h3 : q * A ^ 2 = A ^ 2 * q := mul_comm _ _
    have h4 : (A ^ 2 - 1) + 1 = A ^ 2 := Nat.sub_add_cancel hA2
    omega
  have hzi : ∀ i : Fin d, (z i).natAbs ≤ topRadius A d := by
    intro i
    have hexp : (digitExpansion A vw i).natAbs ≤ M * ∑ ν : Fin g, (A ^ 2 + 1) ^ ν.val := by
      have hterm : ∀ ν : Fin g, (((A ^ 2 + 1 : ℕ) : ℤ) ^ ν.val * ((vw ν).1 i + (A : ℤ) * (vw ν).2 i)).natAbs ≤
          (A ^ 2 + 1) ^ ν.val * M := by
        intro ν
        have hrad := (mem_levelBall_iff A d (vw ν)).mp ((Fintype.mem_piFinset.mp hvw) ν)
        have hsum_le : ((vw ν).1 i).natAbs ^ 2 + ((vw ν).2 i).natAbs ^ 2 ≤ shellCutoff A d :=
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hrad
        have hv : ((vw ν).1 i).natAbs ≤ Nat.sqrt (shellCutoff A d) :=
          Nat.le_sqrt.mpr (by rw [← sq]; exact (Nat.le_add_right _ _).trans hsum_le)
        have hw : ((vw ν).2 i).natAbs ≤ Nat.sqrt (shellCutoff A d) :=
          Nat.le_sqrt.mpr (by rw [← sq]; exact (Nat.le_add_left _ _).trans hsum_le)
        have hlin : ((vw ν).1 i + (A : ℤ) * (vw ν).2 i).natAbs ≤ M := by
          calc ((vw ν).1 i + (A : ℤ) * (vw ν).2 i).natAbs
              ≤ ((vw ν).1 i).natAbs + ((A : ℤ) * (vw ν).2 i).natAbs := Int.natAbs_add_le _ _
            _ = ((vw ν).1 i).natAbs + A * ((vw ν).2 i).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
            _ ≤ Nat.sqrt (shellCutoff A d) + A * Nat.sqrt (shellCutoff A d) := Nat.add_le_add hv (Nat.mul_le_mul_left A hw)
            _ = M := by ring
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left _ hlin
      calc (digitExpansion A vw i).natAbs
          ≤ ∑ ν : Fin g, (((A ^ 2 + 1 : ℕ) : ℤ) ^ ν.val * ((vw ν).1 i + (A : ℤ) * (vw ν).2 i)).natAbs :=
            Int.natAbs_sum_le _ _
        _ ≤ ∑ ν : Fin g, (A ^ 2 + 1) ^ ν.val * M := Finset.sum_le_sum fun ν _ => hterm ν
        _ = M * ∑ ν : Fin g, (A ^ 2 + 1) ^ ν.val := by rw [← Finset.sum_mul, mul_comm]
    have hgeom := geom_sum_B A g
    have hYpos : 0 < (A ^ 2 + 1) ^ g := by positivity
    have hEq : (((A ^ 2 + 1) ^ g : ℕ) : ℤ) * z i = (y i : ℤ) - digitExpansion A vw i := by
      have := hz i; unfold fullDigit at this; linarith only [this]
    have hmul : (A ^ 2 + 1) ^ g * (z i).natAbs ≤ y i + (digitExpansion A vw i).natAbs := by
      have := congrArg Int.natAbs hEq
      rw [Int.natAbs_mul, Int.natAbs_natCast] at this
      rw [this]
      exact (Int.natAbs_sub_le _ _).trans_eq (by rw [Int.natAbs_natCast])
    have h1 : M * ∑ ν : Fin g, (A ^ 2 + 1) ^ ν.val ≤ q * ((A ^ 2 + 1) ^ g - 1) := by
      calc M * ∑ ν : Fin g, (A ^ 2 + 1) ^ ν.val
          ≤ q * A ^ 2 * ∑ ν : Fin g, (A ^ 2 + 1) ^ ν.val := Nat.mul_le_mul_right _ hMq
        _ = q * (A ^ 2 * ∑ ν : Fin g, (A ^ 2 + 1) ^ ν.val) := by ring
        _ = q * ((A ^ 2 + 1) ^ g - 1) := by congr 1; omega
    have hy1 : y i ≤ (A ^ 2 + 1) ^ g - 1 := by have := hy i; omega
    have hlt : (A ^ 2 + 1) ^ g * (z i).natAbs < (A ^ 2 + 1) ^ g * (q + 1) := by
      calc (A ^ 2 + 1) ^ g * (z i).natAbs
          ≤ ((A ^ 2 + 1) ^ g - 1) + q * ((A ^ 2 + 1) ^ g - 1) := hmul.trans (Nat.add_le_add hy1 (hexp.trans h1))
        _ = (q + 1) * ((A ^ 2 + 1) ^ g - 1) := by ring
        _ < (q + 1) * (A ^ 2 + 1) ^ g := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hYpos (by decide)) (Nat.succ_pos q)
        _ = (A ^ 2 + 1) ^ g * (q + 1) := mul_comm _ _
    exact (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)).trans (by simp only [topRadius, q, M]; omega)
  have hsq : ∑ i : Fin d, (z i) ^ 2 ≤ ((d * topRadius A d ^ 2 : ℕ) : ℤ) := by
    have hnat : ∑ i : Fin d, (z i).natAbs ^ 2 ≤ d * topRadius A d ^ 2 := by
      calc ∑ i : Fin d, (z i).natAbs ^ 2
          ≤ ∑ _i : Fin d, topRadius A d ^ 2 := Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (hzi i) 2
        _ = d * topRadius A d ^ 2 := by simp
    calc ∑ i : Fin d, (z i) ^ 2 = ((∑ i : Fin d, (z i).natAbs ^ 2 : ℕ) : ℤ) := by simp
      _ ≤ ((d * topRadius A d ^ 2 : ℕ) : ℤ) := by exact_mod_cast hnat
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_, hsq⟩
  have hi : |z i| ≤ ((d * topRadius A d ^ 2 : ℕ) : ℤ) := by
    have h1 : (z i).natAbs ≤ topRadius A d ^ 2 := (hzi i).trans (by nlinarith)
    have h2 : 1 ≤ d := Nat.pos_of_ne_zero fun hd0 => Fin.elim0 (hd0 ▸ i)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (h1.trans (Nat.le_mul_of_pos_left _ h2))
  exact abs_le.mp hi

theorem sum_validTuples_eq_totalDen {A d g : ℕ} (hA : 1 ≤ A) (y : Fin d → ℕ)
    (hy : ∀ i : Fin d, y i < (A ^ 2 + 1) ^ g) :
    ∑ w ∈ (validTuples A d g).filter (fun w => ∀ i : Fin d, fullDigit A w.1 w.2 i = (y i : ℤ)),
      tupleWeight A d w.1 = (totalDen A d g : ℤ) := by
  classical
  set Yz : ℤ := (((A ^ 2 + 1) ^ g : ℕ) : ℤ)
  have hYpos : 0 < Yz := by positivity
  rw [← sum_tupleWeight_mod_B_pow A d g (fun i => (y i : ℤ))]
  refine Finset.sum_bij (fun w _ => w.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro w hw
    obtain ⟨hval, hdig⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hval).1, fun i => ⟨w.2 i, ?_⟩⟩
    have := hdig i; unfold fullDigit at this; linarith only [this]
  · intro w₁ hw₁ w₂ hw₂ hEq
    dsimp only at hEq
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    refine Prod.ext hEq (funext fun i => ?_)
    have e1 := h1 i; have e2 := h2 i
    unfold fullDigit at e1 e2; rw [hEq] at e1
    exact mul_left_cancel₀ hYpos.ne' (by linarith only [e1, e2])
  · intro vw hvw
    obtain ⟨hball, hdvd⟩ := Finset.mem_filter.mp hvw
    let z : Fin d → ℤ := fun i => ((y i : ℤ) - digitExpansion A vw i) / Yz
    have hz : ∀ i : Fin d, fullDigit A vw z i = (y i : ℤ) := fun i => by
      have hm := Int.mul_ediv_cancel' (hdvd i)
      unfold fullDigit; dsimp only [z]; linarith only [hm]
    exact ⟨(vw, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hball,
      top_z_mem_topBall hA hball hy hz⟩, hz⟩, rfl⟩

theorem redundant_expansion_sum_zsmul {M : Type*} [AddCommGroup M]
    {A d g ℓ : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d) (hg : 1 ≤ g)
    (hℓ : ℓ ≤ ((A ^ 2 + 1) ^ g) ^ d) (F : ℕ → M) :
    ∑ pos : Fin d,
      ∑ w ∈ (validTuples A d g).filter (inBox A d g ℓ pos),
        tupleWeight A d w.1 • F (tupleIndex A w) =
    (totalDen A d g : ℤ) • ∑ j ∈ Finset.range ℓ, F j := by
  classical
  set Y := (A ^ 2 + 1) ^ g
  have hY2 : 2 ≤ Y := by
    calc 2 ≤ A ^ 2 + 1 := by nlinarith
      _ = (A ^ 2 + 1) ^ 1 := (pow_one _).symm
      _ ≤ Y := Nat.pow_le_pow_right (by omega) hg
  have hbox (pos : Fin d) :
      ∑ w ∈ (validTuples A d g).filter (inBox A d g ℓ pos),
        tupleWeight A d w.1 • F (tupleIndex A w) =
      ∑ y ∈ boxSet Y d ℓ pos, (totalDen A d g : ℤ) • F (evalRadix Y y) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := boxSet Y d ℓ pos)
      (g := fun w i => (fullDigit A w.1 w.2 i).toNat)
      (fun w hw => Fintype.mem_piFinset.mpr fun i => ((Finset.mem_filter.mp hw).2 i).2)]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hfib : ((validTuples A d g).filter (inBox A d g ℓ pos)).filter
        (fun w => (fun i => (fullDigit A w.1 w.2 i).toNat) = y) =
        (validTuples A d g).filter (fun w => ∀ i, fullDigit A w.1 w.2 i = (y i : ℤ)) := by
      ext w; simp only [Finset.mem_filter, inBox]
      refine ⟨fun ⟨⟨hv, hin⟩, heq⟩ => ⟨hv, fun i => ?_⟩, fun ⟨hv, heq⟩ => ⟨⟨hv, fun i => ?_⟩, ?_⟩⟩
      · have h0 := (hin i).1; have h1 := congrFun heq i; omega
      · exact ⟨by rw [heq i]; exact Int.natCast_nonneg _,
          by rw [heq i, Int.toNat_natCast]; exact (Fintype.mem_piFinset.mp hy) i⟩
      · funext i; rw [heq i, Int.toNat_natCast]
    have hconst : ∑ w ∈ (validTuples A d g).filter (fun w => ∀ i, fullDigit A w.1 w.2 i = (y i : ℤ)),
        tupleWeight A d w.1 • F (tupleIndex A w) =
        ∑ w ∈ (validTuples A d g).filter (fun w => ∀ i, fullDigit A w.1 w.2 i = (y i : ℤ)),
          tupleWeight A d w.1 • F (evalRadix Y y) :=
      Finset.sum_congr rfl fun w hw => by
        have heq := (Finset.mem_filter.mp hw).2
        have hidx : tupleIndex A w = evalRadix Y y := by
          simp only [tupleIndex, Y]; congr 1; funext i; rw [heq i, Int.toNat_natCast]
        rw [hidx]
    rw [hfib, hconst, ← Finset.sum_smul, sum_validTuples_eq_totalDen hA y (mem_boxSet_lt (by omega) hℓ hy)]
  simp_rw [hbox, ← Finset.smul_sum]
  rw [boxPartition_sum_eq hY2 hd hℓ F]

theorem redundant_expansion_sum {R : Type*} [Ring R]
    {A d g ℓ : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d) (hg : 1 ≤ g)
    (hℓ : ℓ ≤ ((A ^ 2 + 1) ^ g) ^ d) (F : ℕ → R) :
    ∑ pos : Fin d,
      ∑ w ∈ (validTuples A d g).filter (inBox A d g ℓ pos),
        (tupleWeight A d w.1 : R) * F (tupleIndex A w) =
    (totalDen A d g : R) * ∑ j ∈ Finset.range ℓ, F j := by
  simpa only [zsmul_eq_mul, Int.cast_natCast] using redundant_expansion_sum_zsmul hA hd hg hℓ F

end

end LHalf2.BoxPartition
