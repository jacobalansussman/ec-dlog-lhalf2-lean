import LHalf2.ExactSumWidth_P2

/-!
# Full `NodeInput` Encoding Width Bound (`ExactSumWidth`)

Proves `kiltzBox_width_le_overhead`: for any Kiltz box input satisfying `KiltzBoxInputBudget`,
`((encode inp).width : ℝ) ≤ overheadTwo (widthBudgetConst C_in) n`.
-/

namespace LHalf2.ExactSumTM

open Finset BigOperators Real
open ECSolve.TraceCRT.BinaryPT
open ECIdentity.Rate
open Sqrt12.PTKit Sqrt12.NodeTypes
open LHalf2.RateTwo LHalf2.SingleLevelLayout

noncomputable def widthBudgetConst (C_in : ℝ) : ℝ :=
  4 * C_in + 3820 + 256 * ((2 * budgetLogConst C_in + 90 : ℕ) : ℝ)

theorem kiltzBox_width_le_overhead {n : ℕ} (hn : 16 ≤ n) {C_in : ℝ} {S : KiltzBoxSpec} {p e m : ℕ}
    {fRem : List ℕ} {bases : List BaseTermData} {totalExpBound : ℕ}
    (B : KiltzBoxInputBudget n C_in S p e m fRem bases totalExpBound) :
    ((encode (buildKiltzNodeInput S p e m fRem bases totalExpBound)).width : ℝ) ≤
      overheadTwo (widthBudgetConst C_in) n := by
  set K_c := budgetLogConst C_in
  set C_p : ℝ := 4 * C_in + 3800 + 256 * ((2 * K_c + 90 : ℕ) : ℝ)
  have hn4 : 4 ≤ n := by omega
  have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have h1o : (1 : ℝ) ≤ overheadTwo C_p n :=
    one_le_overheadTwo (by dsimp only [C_p]; linarith only [B.hC, Nat.cast_nonneg (α := ℝ) (2 * K_c + 90)])
  have h1oC : (1 : ℝ) ≤ overheadTwo C_in n := one_le_overheadTwo (by linarith only [B.hC])
  have hCin_le : overheadTwo C_in n ≤ overheadTwo C_p n :=
    overheadTwo_mono (by dsimp only [C_p]; linarith only [B.hC, Nat.cast_nonneg (α := ℝ) (2 * K_c + 90)])
  obtain ⟨_, _, hC_ov, hmb, _⟩ := kiltzBox_valid_and_psl hn B
  obtain ⟨_, hpad_ov⟩ := kiltzBox_jw_and_pad hn B
  have hqt_w := width_encode_quadTables_le hn B
  have haff_w := width_encode_affIntervals_le hn B
  set inp0 := buildKiltzNodeInput S p e m fRem bases totalExpBound
  change (inp0.boundC : ℝ) ≤ overheadTwo (C_in + 15) n at hC_ov
  change (inp0.massBits : ℝ) ≤ 16 * (C_in + 20) * (n : ℝ) at hmb
  change (inp0.padLen : ℝ) ≤ overheadTwo C_p n at hpad_ov
  have h_p : inp0.p = p := rfl
  have h_e : inp0.e = e := rfl
  have h_M0 : inp0.M₀ = p ^ e := rfl
  have h_m : inp0.m = m := rfl
  have h_fRem : inp0.fRem = fRem := rfl
  have h_dim : inp0.dim = S.dim := rfl
  have h_bases : inp0.bases = bases := rfl
  have h_sC : inp0.signConst = 0 := rfl
  have h_sL : inp0.signLin = [] := rfl
  have h_qt : inp0.quadTables = S.kiltzQuadTables (p ^ e) := rfl
  have h_aff : inp0.affIntervals = S.kiltzAffIntervals := rfl
  have h_teb : inp0.totalExpBound = totalExpBound := rfl
  have h_pad : inp0.pad.length = inp0.padLen := List.length_replicate
  generalize heq : inp0 = inp at hC_ov hmb hpad_ov h_p h_e h_M0 h_m h_fRem h_dim h_bases h_sC h_sL h_qt h_aff h_teb h_pad ⊢
  clear heq
  have hpe_ge : p ≤ p ^ e := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right B.hp.pos B.he
  have he_lt_sz : e < (p ^ e).size := by
    have h1 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left B.hp.two_le e
    have h2 : 2 ^ e < 2 ^ (p ^ e).size := h1.trans_lt (Nat.lt_size_self _)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
  have hp_w : ((encode inp.p).width : ℝ) ≤ overheadTwo C_p n + 1 := by
    rw [h_p, width_encode_nat]; push_cast
    have h1 : (p.size : ℝ) ≤ ((max (p ^ e) 1).size : ℝ) := by
      exact_mod_cast Nat.size_le_size (hpe_ge.trans (le_max_left _ _))
    linarith only [h1, B.hM0_sz, hCin_le]
  have he_w : ((encode inp.e).width : ℝ) ≤ overheadTwo C_p n + 1 := by
    rw [h_e, width_encode_nat]; push_cast
    have h1 : (e.size : ℝ) ≤ ((max (p ^ e) 1).size : ℝ) := by
      have hsz : e.size ≤ e := Nat.size_le.mpr Nat.lt_two_pow_self
      have hm1 : (p ^ e).size ≤ (max (p ^ e) 1).size := Nat.size_le_size (le_max_left _ _)
      exact_mod_cast (hsz.trans (he_lt_sz.le.trans hm1))
    linarith only [h1, B.hM0_sz, hCin_le]
  have hM0_w : ((encode inp.M₀).width : ℝ) ≤ overheadTwo C_p n + 1 := by
    rw [h_M0, width_encode_nat]; push_cast
    have h1 : ((p ^ e).size : ℝ) ≤ ((max (p ^ e) 1).size : ℝ) := by exact_mod_cast Nat.size_le_size (le_max_left _ _)
    linarith only [h1, B.hM0_sz, hCin_le]
  have hm_w : ((encode inp.m).width : ℝ) ≤ overheadTwo C_p n + 1 := by
    rw [h_m, width_encode_nat]; push_cast
    have h1 : (m.size : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.size_le.mpr Nat.lt_two_pow_self
    linarith only [h1, B.hm_ov, hCin_le]
  have hpoly_w : ∀ l : List ℕ, l.length ≤ m → (∀ c ∈ l, c < p ^ e) →
      ((encode l).width : ℝ) ≤ 4 * overheadTwo (2 * C_in) n := fun l hl hc => by
    have hw := width_encode_list_le l (w := (max (p ^ e) 1).size + 1) fun c hcm => by
      rw [width_encode_nat]; have := Nat.size_le_size ((hc c hcm).le.trans (le_max_left (p ^ e) 1)); omega
    have hw' : ((encode l).width : ℝ) ≤ (m : ℝ) * (((max (p ^ e) 1).size : ℝ) + 2) + 1 := by
      exact_mod_cast hw.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1)
    have h1 : ((max (p ^ e) 1).size : ℝ) + 2 ≤ 3 * overheadTwo C_in n := by linarith only [B.hM0_sz, h1oC]
    have hm2 := mul_le_mul B.hm_ov h1 (by positivity) (overheadTwo_pos _ _).le
    have h2o : overheadTwo C_in n * overheadTwo C_in n = overheadTwo (2 * C_in) n := by
      rw [overheadTwo_mul]; congr 1; ring
    have h1o2 : (1 : ℝ) ≤ overheadTwo (2 * C_in) n := one_le_overheadTwo (by linarith only [B.hC])
    linarith only [hw', hm2, h2o, h1o2]
  have hf_w : ((encode inp.fRem).width : ℝ) ≤ 4 * overheadTwo C_p n := by
    rw [h_fRem]
    exact (hpoly_w fRem B.hf_len.le B.hf_lt).trans (mul_le_mul_of_nonneg_left
      (overheadTwo_mono (by dsimp only [C_p]; linarith only [B.hC, Nat.cast_nonneg (α := ℝ) (2 * K_c + 90)])) (by norm_num))
  have hbases_w : ((encode inp.bases).width : ℝ) ≤ 8 * overheadTwo C_p n := by
    rw [h_bases]
    have hb1 : ∀ b ∈ bases, ((encode b).width : ℝ) ≤ 6 * overheadTwo (2 * C_in) n := fun b hb => by
      have henc : (encode b).width = (encode b.poly).width + (encode b.exp).width + 1 := rfl
      rw [henc]; push_cast
      have hp1 := hpoly_w b.poly (B.hb_len b hb) (B.hb_lt b hb)
      have he1 : ((encode b.exp).width : ℝ) ≤ overheadTwo (2 * C_in) n :=
        (B.hb_exp_w b hb).trans (overheadTwo_mono (by linarith only [B.hC]))
      have h1o2 : (1 : ℝ) ≤ overheadTwo (2 * C_in) n := one_le_overheadTwo (by linarith only [B.hC])
      linarith only [hp1, he1, h1o2]
    have hgen : ∀ l : List BaseTermData, (∀ b ∈ l, b ∈ bases) →
        ((encode l).width : ℝ) ≤ (l.length : ℝ) * (6 * overheadTwo (2 * C_in) n + 1) + 1 := by
      intro l hl; induction l with
      | nil =>
        have h0 : (encode ([] : List BaseTermData)).width = 1 := by decide
        rw [h0]; simp
      | cons b rs ih =>
        have hw : (encode (b :: rs)).width = (encode b).width + (encode rs).width + 1 := rfl
        rw [hw]; simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := hb1 b (hl b List.mem_cons_self)
        have h2 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        rw [add_mul, one_mul]; linarith only [h1, h2]
    have hsum := hgen bases fun _ h => h
    have h1o2 : (1 : ℝ) ≤ overheadTwo (2 * C_in) n := one_le_overheadTwo (by linarith only [B.hC])
    have h7 : 6 * overheadTwo (2 * C_in) n + 1 ≤ 7 * overheadTwo (2 * C_in) n := by linarith only [h1o2]
    have hm := mul_le_mul B.hb_count h7 (by positivity) (overheadTwo_pos _ _).le
    have h3o : overheadTwo C_in n * overheadTwo (2 * C_in) n = overheadTwo (3 * C_in) n := by
      rw [overheadTwo_mul]; congr 1; ring
    have h3le : overheadTwo (3 * C_in) n ≤ overheadTwo C_p n :=
      overheadTwo_mono (by dsimp only [C_p]; linarith only [B.hC, Nat.cast_nonneg (α := ℝ) (2 * K_c + 90)])
    linarith only [hsum, hm, h3o, h3le, h1o]
  have hdim_w : ((encode inp.dim).width : ℝ) ≤ overheadTwo C_p n + 1 := by
    rw [h_dim, width_encode_nat]; push_cast
    have h1 : (S.dim.size : ℝ) ≤ (S.dim : ℝ) := by exact_mod_cast Nat.size_le.mpr Nat.lt_two_pow_self
    have h2 : (S.dim : ℝ) ≤ overheadTwo 10 n := poly_le_overheadTwo hn (by
      have hdim := dim_kiltz_le_sqrt hn4 S B.hd B.hg
      have ha : √(n : ℝ) ≤ (n : ℝ) := by nlinarith only [hnsq, hsq4]
      have hb : √(n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [ha, hsq4]
      linarith only [hdim, hb])
    have h10 := overheadTwo_mono (n := n) (show (10 : ℝ) ≤ C_p by dsimp only [C_p]; linarith only [B.hC, Nat.cast_nonneg (α := ℝ) (2 * K_c + 90)])
    linarith only [h1, h2, h10]
  have hC_w : ((encode inp.boundC).width : ℝ) ≤ overheadTwo C_p n + 1 := by
    rw [width_encode_nat]; push_cast
    have h1 : (inp.boundC.size : ℝ) ≤ (inp.boundC : ℝ) := by exact_mod_cast Nat.size_le.mpr Nat.lt_two_pow_self
    have h15 := overheadTwo_mono (n := n) (show C_in + 15 ≤ C_p by dsimp only [C_p]; linarith only [B.hC, Nat.cast_nonneg (α := ℝ) (2 * K_c + 90)])
    linarith only [h1, hC_ov, h15]
  have hteb_w : ((encode inp.totalExpBound).width : ℝ) ≤ overheadTwo C_p n + 1 := by
    rw [h_teb, width_encode_nat]; push_cast
    have h1 : (totalExpBound.size : ℝ) ≤ (totalExpBound : ℝ) := by exact_mod_cast Nat.size_le.mpr Nat.lt_two_pow_self
    linarith only [h1, B.hteb_ov, hCin_le]
  have hmass_w : ((encode inp.massBoundB).width : ℝ) ≤ overheadTwo C_p n + 1 := by
    rw [width_encode_nat]; push_cast
    have hKc_bd : C_in + 20 ≤ overheadTwo (K_c : ℝ) n := by
      have h1 : (⌈C_in⌉₊ + 20 : ℕ) ≤ 2 ^ Nat.clog 2 (⌈C_in⌉₊ + 20) := Nat.le_pow_clog (by decide) _
      have h2 : C_in + 20 ≤ ((⌈C_in⌉₊ + 20 : ℕ) : ℝ) := by push_cast; linarith only [Nat.le_ceil C_in]
      have h3 : ((2 ^ Nat.clog 2 (⌈C_in⌉₊ + 20) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((K_c : ℝ) * √(n : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hle : (Nat.clog 2 (⌈C_in⌉₊ + 20) : ℝ) ≤ (K_c : ℝ) := by dsimp only [K_c, budgetLogConst]; push_cast; linarith only []
        exact hle.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hsq4]))
      exact h2.trans ((by exact_mod_cast h1 : _ ≤ ((2 ^ Nat.clog 2 (⌈C_in⌉₊ + 20) : ℕ) : ℝ)).trans h3)
    have h16n : 16 * (n : ℝ) ≤ overheadTwo 10 n := poly_le_overheadTwo hn (by
      have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hn16])
    have hm : 16 * (C_in + 20) * (n : ℝ) ≤ overheadTwo ((K_c : ℝ) + 10) n := by
      have h := mul_le_mul hKc_bd h16n (by positivity) (overheadTwo_pos _ _).le
      rw [overheadTwo_mul] at h; linarith only [h]
    have hKle : overheadTwo ((K_c : ℝ) + 10) n ≤ overheadTwo C_p n := by
      refine overheadTwo_mono ?_; dsimp only [C_p]; push_cast; linarith only [B.hC, Nat.cast_nonneg (α := ℝ) K_c]
    have hmb' : (inp.massBoundB.size : ℝ) ≤ 16 * (C_in + 20) * (n : ℝ) := hmb
    linarith only [hmb', hm, hKle]
  have hpl_w : ((encode inp.padLen).width : ℝ) ≤ overheadTwo C_p n + 1 := by
    rw [width_encode_nat]; push_cast
    have h1 : (inp.padLen.size : ℝ) ≤ (inp.padLen : ℝ) := by exact_mod_cast Nat.size_le.mpr Nat.lt_two_pow_self
    linarith only [h1, hpad_ov]
  have hpad_w : ((encode inp.pad).width : ℝ) ≤ 5 * overheadTwo C_p n := by
    have hw : (encode inp.pad).width ≤ 4 * inp.padLen + 1 := h_pad ▸ width_encode_bool_list_le inp.pad
    have hwr : ((encode inp.pad).width : ℝ) ≤ 4 * (inp.padLen : ℝ) + 1 := by exact_mod_cast hw
    linarith only [hwr, hpad_ov, h1o]
  have hsign_w : ((encode inp.signConst).width : ℝ) + ((encode inp.signLin).width : ℝ) ≤ 10 := by
    rw [h_sC, h_sL]
    have h1 : (encode (0 : ℤ)).width ≤ 6 := by decide
    have h2 : (encode ([] : List ℤ)).width = 1 := by decide
    exact_mod_cast (by omega : (encode (0 : ℤ)).width + (encode ([] : List ℤ)).width ≤ 10)
  have hqt_w' : ((encode inp.quadTables).width : ℝ) ≤ overheadTwo C_p n :=
    (h_qt.symm ▸ hqt_w).trans (overheadTwo_mono (by dsimp only [C_p]; linarith only [B.hC, Nat.cast_nonneg (α := ℝ) (2 * K_c + 90)]))
  have haff_w' : ((encode inp.affIntervals).width : ℝ) ≤ overheadTwo C_p n :=
    (h_aff.symm ▸ haff_w).trans (overheadTwo_mono (by dsimp only [C_p]; linarith only [B.hC, Nat.cast_nonneg (α := ℝ) (2 * K_c + 90)]))
  have henc_inp : (encode inp).width =
      ((encode inp.p).width + (encode inp.e).width + (encode inp.M₀).width + (encode inp.m).width + 3) +
      ((encode inp.fRem).width + (encode inp.dim).width + (encode inp.bases).width + (encode inp.signConst).width + 3) + 1 +
      (((encode inp.signLin).width + (encode inp.quadTables).width + (encode inp.affIntervals).width + (encode inp.boundC).width + 3) +
       ((encode inp.totalExpBound).width + (encode inp.massBoundB).width + (encode inp.padLen).width + (encode inp.pad).width + 3) + 1) + 1 := by
    have h0 : (encode inp).width =
        ((((encode inp.p).width + ((encode inp.e).width + ((encode inp.M₀).width + (encode inp.m).width + 1) + 1) + 1) +
          ((encode inp.fRem).width + ((encode inp.dim).width + ((encode inp.bases).width + (encode inp.signConst).width + 1) + 1) + 1) + 1) +
         (((encode inp.signLin).width + ((encode inp.quadTables).width + ((encode inp.affIntervals).width + (encode inp.boundC).width + 1) + 1) + 1) +
          ((encode inp.totalExpBound).width + ((encode inp.massBoundB).width + ((encode inp.padLen).width + (encode inp.pad).width + 1) + 1) + 1) + 1) + 1) := rfl
    omega
  have h64 : (64 : ℝ) ≤ overheadTwo 20 n := by
    have : (64 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ) := by norm_num
    exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsq4]))
  rw [henc_inp]; push_cast
  calc _ ≤ 64 * overheadTwo C_p n := by
        linarith only [hp_w, he_w, hM0_w, hm_w, hf_w, hdim_w, hbases_w, hsign_w, hqt_w', haff_w', hC_w, hteb_w, hmass_w, hpl_w, hpad_w, h1o]
    _ ≤ overheadTwo 20 n * overheadTwo C_p n := mul_le_mul_of_nonneg_right h64 (overheadTwo_pos _ _).le
    _ = overheadTwo (widthBudgetConst C_in) n := by rw [overheadTwo_mul]; congr 1; dsimp only [widthBudgetConst, C_p]; ring

end LHalf2.ExactSumTM
