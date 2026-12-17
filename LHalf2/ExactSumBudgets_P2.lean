import LHalf2.ExactSumBudgets_P1

/-!
# Kiltz Single-Level Validity, Mass-Bits, & Prime-Search Budgets (`ExactSumBudgets_P2`)

Proves `kiltzBox_boundC_and_mass` and `kiltzBox_valid_and_psl` for any `KiltzBoxInputBudget`.
-/

namespace LHalf2.ExactSumTM

open Finset BigOperators Real
open Sqrt12.NodeTypes Sqrt12.ModularShell
open LHalf2.RateTwo LHalf2.SingleLevelLayout

theorem kiltzBox_boundC_and_mass {n : ℕ} (hn : 16 ≤ n) {C_in : ℝ} {S : KiltzBoxSpec} {p e m : ℕ}
    {fRem : List ℕ} {bases : List BaseTermData} {totalExpBound : ℕ}
    (B : KiltzBoxInputBudget n C_in S p e m fRem bases totalExpBound) :
    let inp := buildKiltzNodeInput S p e m fRem bases totalExpBound
    inp.Valid ∧
    (S.maxCutoffPlusOne : ℝ) ≤ overheadTwo (C_in + 15) n ∧
    (inp.boundC : ℝ) ≤ overheadTwo (C_in + 15) n ∧
    (inp.massBits : ℝ) ≤ 16 * (C_in + 20) * (n : ℝ) := by
  intro inp0
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have hValid : inp0.Valid :=
    buildKiltzNodeInput_valid S B.hlo_lt B.hp B.he B.hm B.hf_len B.hf_lt B.hb_len B.hb_lt B.hb_pos B.hb_sum
  have hdim_le : (S.dim : ℝ) ≤ 15 * √(n : ℝ) := dim_kiltz_le_sqrt hn4 S B.hd B.hg
  have hH_ov : ((shellCutoff S.A S.d + 1 : ℕ) : ℝ) ≤ overheadTwo 15 n := by
    rw [B.hA, B.hd]
    have hdiv : shellCutoff (ATwo n) (dTwo n) + 1 ≤ (2 * dTwo n + 1) * BTwo n ^ 2 := by
      unfold shellCutoff
      have hB : ATwo n ^ 2 + 1 = BTwo n := rfl
      have hB1 : 1 ≤ BTwo n ^ 2 := Nat.succ_le_of_lt (by unfold BTwo; positivity)
      have h1 : dTwo n * (4 * BTwo n) ^ 2 / 12 ≤ 2 * dTwo n * BTwo n ^ 2 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by decide)]
        have e1 : dTwo n * (4 * BTwo n) ^ 2 = 16 * (dTwo n * BTwo n ^ 2) := by ring
        have e2 : 2 * dTwo n * BTwo n ^ 2 * 12 = 24 * (dTwo n * BTwo n ^ 2) := by ring
        omega
      rw [hB]; nlinarith only [h1, hB1]
    have hcast : ((shellCutoff (ATwo n) (dTwo n) + 1 : ℕ) : ℝ) ≤ (2 * (dTwo n : ℝ) + 1) * (BTwo n : ℝ) ^ 2 := by
      exact_mod_cast hdiv
    have hB2 : (BTwo n : ℝ) ^ 2 ≤ overheadTwo 5 n := by
      calc (BTwo n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (√(n : ℝ) + 3)) ^ 2 := pow_le_pow_left₀ (by positivity) (BTwo_le_overhead hn1) 2
        _ = (2 : ℝ) ^ (2 * √(n : ℝ) + 6) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
        _ ≤ overheadTwo 5 n := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsq4])
    have hd_ov : 2 * (dTwo n : ℝ) + 1 ≤ overheadTwo 10 n := by
      refine poly_le_overheadTwo hn ?_
      have hd3 := dTwo_le_three_sqrt hn4
      have : √(n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1 : √(n : ℝ) ≤ (n : ℝ) := by nlinarith only [hnsq, hsq4]
        nlinarith only [h1, hsq4, hnsq]
      linarith only [hd3, this, hsq4]
    calc _ ≤ overheadTwo 10 n * overheadTwo 5 n := hcast.trans (mul_le_mul hd_ov hB2 (by positivity) (overheadTwo_pos _ _).le)
      _ = overheadTwo 15 n := by rw [overheadTwo_mul]; norm_num
  have hmaxC : (S.maxCutoffPlusOne : ℝ) ≤ overheadTwo (C_in + 15) n := by
    unfold KiltzBoxSpec.maxCutoffPlusOne; rw [Nat.cast_max]
    exact max_le (hH_ov.trans (overheadTwo_mono (by linarith only [B.hC])))
      (B.hV_ov.trans (overheadTwo_mono (by linarith only [B.hC])))
  have hC_ov : (S.boundC : ℝ) ≤ overheadTwo (C_in + 15) n := by
    have : S.boundC ≤ S.maxCutoffPlusOne := by unfold KiltzBoxSpec.boundC KiltzBoxSpec.maxCutoffPlusOne; omega
    exact (by exact_mod_cast this : (S.boundC : ℝ) ≤ (S.maxCutoffPlusOne : ℝ)).trans hmaxC
  have hmb : (inp0.massBits : ℝ) ≤ 16 * (C_in + 20) * (n : ℝ) := by
    change (S.massBoundB.size : ℝ) ≤ _
    unfold KiltzBoxSpec.massBoundB
    have hbase : ((3 + 2 * S.maxCutoffPlusOne : ℕ) : ℝ) ≤ overheadTwo (C_in + 18) n := by
      have h3o : (3 : ℝ) ≤ overheadTwo 3 n := by
        have : (3 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
        exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsq4]))
      have h1 : (3 : ℝ) ≤ overheadTwo (C_in + 15) n := h3o.trans (overheadTwo_mono (by linarith only [B.hC]))
      push_cast
      calc 3 + 2 * (S.maxCutoffPlusOne : ℝ) ≤ 3 * overheadTwo (C_in + 15) n := by linarith only [hmaxC, h1]
        _ ≤ overheadTwo 3 n * overheadTwo (C_in + 15) n := mul_le_mul_of_nonneg_right h3o (overheadTwo_pos _ _).le
        _ = overheadTwo (C_in + 18) n := by rw [overheadTwo_mul]; congr 1; ring
    have hsz_b := nat_size_le_of_overheadTwo (by omega) (by linarith only [B.hC]) hbase
    have hsz_p : ((3 + 2 * S.maxCutoffPlusOne) ^ S.dim).size ≤ S.dim * (3 + 2 * S.maxCutoffPlusOne).size + 1 := by
      by_cases hd0 : S.dim = 0
      · simp [hd0]
      · refine (Nat.size_le.mpr ?_).trans (Nat.le_succ _)
        calc (3 + 2 * S.maxCutoffPlusOne) ^ S.dim
            < (2 ^ (3 + 2 * S.maxCutoffPlusOne).size) ^ S.dim :=
              Nat.pow_lt_pow_left (Nat.lt_size_self _) hd0
          _ = 2 ^ (S.dim * (3 + 2 * S.maxCutoffPlusOne).size) := by rw [← pow_mul, mul_comm]
    have hc : (((3 + 2 * S.maxCutoffPlusOne) ^ S.dim).size : ℝ) ≤ (S.dim : ℝ) * ((3 + 2 * S.maxCutoffPlusOne).size : ℝ) + 1 := by
      exact_mod_cast hsz_p
    have hm := mul_le_mul hdim_le hsz_b (by positivity) (by positivity)
    have hprod : 15 * √(n : ℝ) * ((C_in + 18 + 1) * √(n : ℝ)) = 15 * (C_in + 19) * (n : ℝ) := by
      linear_combination 15 * (C_in + 19) * hnsq
    have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hc, hm, hprod, hn16, B.hC]
  exact ⟨hValid, hmaxC, hC_ov, hmb⟩

theorem kiltzBox_valid_and_psl {n : ℕ} (hn : 16 ≤ n) {C_in : ℝ} {S : KiltzBoxSpec} {p e m : ℕ}
    {fRem : List ℕ} {bases : List BaseTermData} {totalExpBound : ℕ}
    (B : KiltzBoxInputBudget n C_in S p e m fRem bases totalExpBound) :
    let inp := buildKiltzNodeInput S p e m fRem bases totalExpBound
    inp.Valid ∧
    (S.maxCutoffPlusOne : ℝ) ≤ overheadTwo (C_in + 15) n ∧
    (inp.boundC : ℝ) ≤ overheadTwo (C_in + 15) n ∧
    (inp.massBits : ℝ) ≤ 16 * (C_in + 20) * (n : ℝ) ∧
    (inp.primeSearchLimit : ℝ) ≤ overheadTwo (4 * C_in + 60) n := by
  intro inp0
  have hn4 : 4 ≤ n := by omega
  have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have h2ov : (2 : ℝ) ≤ overheadTwo 1 n := two_le_overheadTwo le_rfl (by omega)
  obtain ⟨hValid, hmaxC, hC_ov, hmb⟩ := kiltzBox_boundC_and_mass hn B
  change inp0.Valid at hValid
  change (inp0.boundC : ℝ) ≤ overheadTwo (C_in + 15) n at hC_ov
  change (inp0.massBits : ℝ) ≤ 16 * (C_in + 20) * (n : ℝ) at hmb
  have hdim_le : (S.dim : ℝ) ≤ 15 * √(n : ℝ) := dim_kiltz_le_sqrt hn4 S B.hd B.hg
  have h_dim : inp0.dim = S.dim := rfl
  have h_m : inp0.m = m := rfl
  have h_M0 : inp0.M₀ = p ^ e := rfl
  have h_C : inp0.boundC = S.boundC := rfl
  have h_teb : inp0.totalExpBound = totalExpBound := rfl
  have h_qt_len : inp0.quadTables.length = gTwo n + 1 := by
    change (S.kiltzQuadTables (p ^ e)).length = gTwo n + 1; rw [S.kiltzQuadTables_length, B.hg]
  generalize heq : inp0 = inp at hValid hC_ov hmb h_dim h_m h_M0 h_C h_teb h_qt_len ⊢
  clear heq inp0
  have hdeg : (inp.degBound : ℝ) ≤ overheadTwo (2 * C_in) n := by
    unfold NodeInput.degBound; rw [h_m, h_teb]
    have hm1 : ((m - 1 : ℕ) : ℝ) ≤ overheadTwo C_in n :=
      (by exact_mod_cast Nat.sub_le m 1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ)).trans B.hm_ov
    rw [Nat.cast_mul, show 2 * C_in = C_in + C_in by ring, ← overheadTwo_mul]
    exact mul_le_mul hm1 B.hteb_ov (by positivity) (overheadTwo_pos _ _).le
  have hcbb : (inp.coeffBoundBits : ℝ) ≤ overheadTwo (2 * C_in + 20) n := by
    unfold NodeInput.coeffBoundBits; rw [h_dim, h_C, h_qt_len, h_M0, h_teb, h_m]
    have h2C : ((2 * S.boundC + 1).size : ℝ) ≤ (C_in + 17 + 1) * √(n : ℝ) := by
      apply nat_size_le_of_overheadTwo (by omega) (by linarith only [B.hC])
      have h1 : (1 : ℝ) ≤ overheadTwo (C_in + 15) n := one_le_overheadTwo (by linarith only [B.hC])
      have h3o : (3 : ℝ) ≤ overheadTwo 2 n := by
        have : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by norm_num
        exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsq4]))
      rw [h_C] at hC_ov; push_cast
      calc 2 * (S.boundC : ℝ) + 1 ≤ 3 * overheadTwo (C_in + 15) n := by linarith only [hC_ov, h1]
        _ ≤ overheadTwo 2 n * overheadTwo (C_in + 15) n := mul_le_mul_of_nonneg_right h3o (overheadTwo_pos _ _).le
        _ = overheadTwo (C_in + 17) n := by rw [overheadTwo_mul]; congr 1; ring
    have ht1 : (S.dim : ℝ) * ((2 * S.boundC + 1).size : ℝ) ≤ overheadTwo (2 * C_in + 17) n := by
      have hm := mul_le_mul hdim_le h2C (by positivity) (by positivity)
      have hprod : 15 * √(n : ℝ) * ((C_in + 17 + 1) * √(n : ℝ)) = 15 * (C_in + 18) * (n : ℝ) := by
        linear_combination 15 * (C_in + 18) * hnsq
      have h15 : 15 * (C_in + 18) ≤ 24 * overheadTwo (2 * C_in + 7) n := by
        have hC2 : C_in ≤ (2 : ℝ) ^ C_in := by
          have hl : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
          rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
          have harg : 0 ≤ C_in * Real.log 2 := mul_nonneg (by linarith only [B.hC]) (by linarith only [hl])
          have h2e := Real.sum_le_exp_of_nonneg harg 3
          simp [Finset.sum_range_succ, Nat.factorial] at h2e
          have hlb : 0.69 * C_in ≤ C_in * Real.log 2 := by nlinarith only [hl, B.hC]
          have hsq : (0.69 * C_in) ^ 2 ≤ (C_in * Real.log 2) ^ 2 := pow_le_pow_left₀ (by linarith only [B.hC]) hlb 2
          nlinarith only [h2e, hlb, hsq, B.hC]
        have h32 : (2 : ℝ) ^ (5 : ℝ) = 32 := by norm_num
        have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ C_in := Real.one_le_rpow (by norm_num) (by linarith only [B.hC])
        have hexp : C_in + 18 ≤ (2 : ℝ) ^ (C_in + 5) := by rw [Real.rpow_add (by norm_num), h32]; linarith only [hC2, h1']
        have hle : C_in + 18 ≤ overheadTwo (2 * C_in + 7) n :=
          hexp.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hsq4, B.hC]))
        linarith only [hle, overheadTwo_pos (2 * C_in + 7) n]
      have hn2 : 24 * (n : ℝ) ^ 2 ≤ overheadTwo 10 n := poly_le_overheadTwo hn le_rfl
      have hn16 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith only [h1]
      calc _ ≤ 15 * (C_in + 18) * (n : ℝ) := by linarith only [hm, hprod]
        _ ≤ (24 * overheadTwo (2 * C_in + 7) n) * (n : ℝ) ^ 2 :=
            mul_le_mul h15 hn16 (by positivity) (by positivity [overheadTwo_pos (2 * C_in + 7) n])
        _ = overheadTwo (2 * C_in + 7) n * (24 * (n : ℝ) ^ 2) := by ring
        _ ≤ overheadTwo (2 * C_in + 7) n * overheadTwo 10 n := mul_le_mul_of_nonneg_left hn2 (overheadTwo_pos _ _).le
        _ = overheadTwo (2 * C_in + 17) n := by rw [overheadTwo_mul]; congr 1; ring
    have ht2 : ((gTwo n + 1 : ℕ) : ℝ) * ((max (p ^ e) 1).size : ℝ) ≤ overheadTwo (2 * C_in + 17) n := by
      have hg_ov : ((gTwo n + 1 : ℕ) : ℝ) ≤ overheadTwo 10 n := by
        refine poly_le_overheadTwo hn ?_
        have hcl : (Nat.clog 2 n : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self (n := n)).le
        have hsq_n : √(n : ℝ) ≤ (n : ℝ) := by nlinarith only [hnsq, hsq4]
        have hsq_le : √(n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hsq_n, hsq4]
        push_cast; linarith only [gTwo_le_two_sqrt_clog hn4, Real.sqrt_le_sqrt hcl, hsq_le, hsq4]
      calc _ ≤ overheadTwo 10 n * overheadTwo C_in n := mul_le_mul hg_ov B.hM0_sz (by positivity) (overheadTwo_pos _ _).le
        _ = overheadTwo (C_in + 10) n := by rw [overheadTwo_mul]; congr 1; ring
        _ ≤ overheadTwo (2 * C_in + 17) n := overheadTwo_mono (by linarith only [B.hC])
    have ht3 : (totalExpBound : ℝ) * ((max (m * p ^ e) 1).size : ℝ) ≤ overheadTwo (2 * C_in + 17) n := by
      have hM1 : 1 ≤ p ^ e := Nat.one_le_pow _ _ B.hp.pos
      have hsz : (max (m * p ^ e) 1).size ≤ m.size + (max (p ^ e) 1).size := by
        rw [max_eq_left (Nat.mul_pos B.hm hM1), max_eq_left hM1]
        apply Nat.size_le.mpr
        calc m * p ^ e < 2 ^ m.size * 2 ^ (p ^ e).size :=
              Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)
          _ = 2 ^ (m.size + (p ^ e).size) := (pow_add 2 _ _).symm
      have hmsz : (m.size : ℝ) ≤ overheadTwo C_in n :=
        (by exact_mod_cast Nat.size_le.mpr Nat.lt_two_pow_self : (m.size : ℝ) ≤ (m : ℝ)).trans B.hm_ov
      have hsum : ((max (m * p ^ e) 1).size : ℝ) ≤ overheadTwo (C_in + 1) n := by
        have hc : ((max (m * p ^ e) 1).size : ℝ) ≤ (m.size : ℝ) + ((max (p ^ e) 1).size : ℝ) := by exact_mod_cast hsz
        calc _ ≤ 2 * overheadTwo C_in n := by linarith only [hc, hmsz, B.hM0_sz]
          _ ≤ overheadTwo 1 n * overheadTwo C_in n := mul_le_mul_of_nonneg_right h2ov (overheadTwo_pos _ _).le
          _ = overheadTwo (C_in + 1) n := by rw [overheadTwo_mul]; congr 1; ring
      calc _ ≤ overheadTwo C_in n * overheadTwo (C_in + 1) n := mul_le_mul B.hteb_ov hsum (by positivity) (overheadTwo_pos _ _).le
        _ = overheadTwo (2 * C_in + 1) n := by rw [overheadTwo_mul]; congr 1; ring
        _ ≤ overheadTwo (2 * C_in + 17) n := overheadTwo_mono (by norm_num)
    have h2o : (2 : ℝ) ≤ overheadTwo (2 * C_in + 17) n := h2ov.trans (overheadTwo_mono (by linarith only [B.hC]))
    have h4o : (4 : ℝ) ≤ overheadTwo 3 n := by
      have : (4 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
      exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsq4]))
    push_cast
    have ht2' : ((gTwo n : ℝ) + 1) * ((max (p ^ e) 1).size : ℝ) ≤ overheadTwo (2 * C_in + 17) n := by
      simpa [Nat.cast_add, Nat.cast_one] using ht2
    calc _ ≤ 4 * overheadTwo (2 * C_in + 17) n := by linarith only [h2o, ht1, ht2', ht3]
      _ ≤ overheadTwo 3 n * overheadTwo (2 * C_in + 17) n := mul_le_mul_of_nonneg_right h4o (overheadTwo_pos _ _).le
      _ = overheadTwo (2 * C_in + 20) n := by rw [overheadTwo_mul]; congr 1; ring
  have hpsl : (inp.primeSearchLimit : ℝ) ≤ overheadTwo (4 * C_in + 60) n := by
    unfold NodeInput.primeSearchLimit; dsimp only
    set L := max inp.degBound 2 + 1 + (inp.coeffBoundBits + 1)
    have hL : (L : ℝ) ≤ overheadTwo (2 * C_in + 25) n := by
      have hm : max (inp.degBound : ℝ) 2 ≤ overheadTwo (2 * C_in + 20) n :=
        max_le (hdeg.trans (overheadTwo_mono (by norm_num))) (h2ov.trans (overheadTwo_mono (by linarith only [B.hC])))
      have h2' : (2 : ℝ) ≤ overheadTwo (2 * C_in + 20) n := h2ov.trans (overheadTwo_mono (by linarith only [B.hC]))
      have h3o : (3 : ℝ) ≤ overheadTwo 5 n := by
        have : (3 : ℝ) ≤ (2 : ℝ) ^ (5 : ℝ) := by norm_num
        exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsq4]))
      dsimp only [L]; push_cast
      calc _ ≤ 3 * overheadTwo (2 * C_in + 20) n := by linarith only [hm, hcbb, h2']
        _ ≤ overheadTwo 5 n * overheadTwo (2 * C_in + 20) n := mul_le_mul_of_nonneg_right h3o (overheadTwo_pos _ _).le
        _ = overheadTwo (2 * C_in + 25) n := by rw [overheadTwo_mul]; congr 1; ring
    have hLsz : ((1 + L.size : ℕ) : ℝ) ≤ overheadTwo (2 * C_in + 27) n := by
      have h1 : (1 + L.size : ℕ) ≤ 1 + L := Nat.add_le_add_left (Nat.size_le.mpr Nat.lt_two_pow_self) 1
      have h1o : (1 : ℝ) ≤ overheadTwo (2 * C_in + 25) n := one_le_overheadTwo (by linarith only [B.hC])
      calc ((1 + L.size : ℕ) : ℝ) ≤ 1 + (L : ℝ) := by exact_mod_cast h1
        _ ≤ 2 * overheadTwo (2 * C_in + 25) n := by linarith only [hL, h1o]
        _ ≤ overheadTwo 2 n * overheadTwo (2 * C_in + 25) n :=
            mul_le_mul_of_nonneg_right (h2ov.trans (overheadTwo_mono (by norm_num))) (overheadTwo_pos _ _).le
        _ = overheadTwo (2 * C_in + 27) n := by rw [overheadTwo_mul]; congr 1; ring
    have h16o : (16 : ℝ) ≤ overheadTwo 8 n := by
      have : (16 : ℝ) ≤ (2 : ℝ) ^ (8 : ℝ) := by norm_num
      exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsq4]))
    have hc : ((16 * L * (1 + L.size) : ℕ) : ℝ) = 16 * (L : ℝ) * ((1 + L.size : ℕ) : ℝ) := by push_cast; ring
    rw [hc]
    calc _ ≤ (overheadTwo 8 n * overheadTwo (2 * C_in + 25) n) * overheadTwo (2 * C_in + 27) n :=
          mul_le_mul (mul_le_mul h16o hL (Nat.cast_nonneg _) (overheadTwo_pos _ _).le) hLsz (Nat.cast_nonneg _)
            (mul_nonneg (overheadTwo_pos _ _).le (overheadTwo_pos _ _).le)
      _ = overheadTwo (4 * C_in + 60) n := by rw [overheadTwo_mul, overheadTwo_mul]; congr 1; ring
  exact ⟨hValid, hmaxC, hC_ov, hmb, hpsl⟩

end LHalf2.ExactSumTM
