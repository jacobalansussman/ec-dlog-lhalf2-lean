import LHalf2.ExactSumBudgets_P3

/-!
# Kiltz Single-Level `jwBoxBound` & `padLen` Budgets (`ExactSumBudgets`)

Composes `ExactSumBudgets_P1`–`P3` to prove `kiltzBox_jw_and_pad`:
- `((jwScaleRadices inp).prod : ℝ) ≤ overheadTwo _ n * n^(dTwo n / 2)`
- `(inp.padLen : ℝ) ≤ overheadTwo _ n`
-/

namespace LHalf2.ExactSumTM

open Finset BigOperators Real
open ECIdentity.Rate
open Sqrt12.NodeTypes Sqrt12.JointWindows Sqrt12.JointWindowPT
open LHalf2.RateTwo LHalf2.SingleLevelLayout

private lemma kiltzBox_jwLogNG_le {n K_c : ℕ} (hn : 16 ≤ n) (hK10 : 10 ≤ K_c) (inp : NodeInput)
    (h_aff_len : inp.affIntervals.length = dTwo n)
    (hiv_fac : ∀ iv ∈ inp.affIntervals, ((1 + 2 * jwLevelAt inp iv.len : ℕ) : ℝ) ≤ (4 * (K_c : ℝ) + 60) * scale n) :
    (jwLogNG inp : ℝ) ≤ 100 * (K_c : ℝ) * (n : ℝ) := by
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have hlog1 : (1 : ℝ) ≤ logb 2 (n : ℝ) := log₂_ge_one hn1
  have hcl_le_2l : (Nat.clog 2 n : ℝ) ≤ 2 * logb 2 (n : ℝ) := by
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self (by decide) hn1
    have h1 : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < logb 2 (n : ℝ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast]; exact_mod_cast hlt
    have hcl1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn1
    rw [Nat.cast_sub hcl1, Nat.cast_one] at h1; linarith only [h1, hlog1]
  have hK10_r : (10 : ℝ) ≤ (K_c : ℝ) := by exact_mod_cast hK10
  have hn_cl : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by exact_mod_cast Nat.le_pow_clog (by decide) n
  unfold jwLogNG
  have hterm : ∀ iv ∈ inp.affIntervals, ((1 + 2 * jwLevelAt inp iv.len).size : ℝ) ≤ 20 * (K_c : ℝ) * √(n : ℝ) := fun iv hiv => by
    have h1 := hiv_fac iv hiv
    have hsc_le : scale n ≤ (n : ℝ) := by
      unfold scale; rw [Real.sqrt_mul (by positivity)]
      have : √(logb 2 (n : ℝ)) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (log₂_le_self n)
      calc √(n : ℝ) * √(logb 2 (n : ℝ)) ≤ √(n : ℝ) * √(n : ℝ) := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
        _ = (n : ℝ) := hnsq
    have hlt_pow : 1 + 2 * jwLevelAt inp iv.len < 2 ^ (K_c + 6 + Nat.clog 2 n) := by
      have h1' : (1 + 2 * jwLevelAt inp iv.len : ℝ) < (2 : ℝ) ^ (K_c + 6 + Nat.clog 2 n) := by
        have h4K : 4 * (K_c : ℝ) + 60 < (2 : ℝ) ^ (K_c + 6) := by
          have h2K : (K_c : ℝ) ≤ (2 : ℝ) ^ K_c := by exact_mod_cast (Nat.lt_two_pow_self (n := K_c)).le
          have h64 : (2 : ℝ) ^ 6 = 64 := by norm_num
          rw [pow_add, h64]; nlinarith only [h2K, hK10_r]
        rw [pow_add]
        have h4K_nn : (0 : ℝ) ≤ 4 * (K_c : ℝ) + 60 := by linarith only [hK10_r]
        have h2cl_pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 n) := pow_pos (by norm_num) _
        have hstep1 : (4 * (K_c : ℝ) + 60) * scale n ≤ (4 * (K_c : ℝ) + 60) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hsc_le h4K_nn
        have hstep2 : (4 * (K_c : ℝ) + 60) * (n : ℝ) ≤ (4 * (K_c : ℝ) + 60) * (2 : ℝ) ^ (Nat.clog 2 n) :=
          mul_le_mul_of_nonneg_left hn_cl h4K_nn
        have hstep3 : (4 * (K_c : ℝ) + 60) * (2 : ℝ) ^ (Nat.clog 2 n) < (2 : ℝ) ^ (K_c + 6) * (2 : ℝ) ^ (Nat.clog 2 n) :=
          mul_lt_mul_of_pos_right h4K h2cl_pos
        have h1'' : (1 + 2 * jwLevelAt inp iv.len : ℝ) ≤ (4 * (K_c : ℝ) + 60) * scale n := by exact_mod_cast h1
        exact h1''.trans_lt (hstep1.trans_lt (hstep2.trans_lt hstep3))
      exact_mod_cast h1'
    have hsz' : ((1 + 2 * jwLevelAt inp iv.len).size : ℝ) ≤ (K_c : ℝ) + 6 + (Nat.clog 2 n : ℝ) := by
      exact_mod_cast Nat.size_le.mpr hlt_pow
    have hcl_sq : (Nat.clog 2 n : ℝ) ≤ 8 * √(n : ℝ) := by linarith only [hcl_le_2l, log₂_le_four_sqrt n]
    nlinarith only [hsz', hcl_sq, hK10_r, hsq4]
  have hgen : ∀ l : List AffIntervalData, (∀ iv ∈ l, iv ∈ inp.affIntervals) →
      ((l.map fun iv => (1 + 2 * jwLevelAt inp iv.len).size).sum : ℝ) ≤ (l.length : ℝ) * (20 * (K_c : ℝ) * √(n : ℝ)) := by
    intro l hl; induction l with
    | nil => simp
    | cons iv rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hterm iv (hl iv List.mem_cons_self)
      have h2 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      rw [add_mul, one_mul]; linarith only [h1, h2]
  have hsum := hgen inp.affIntervals fun _ h => h
  rw [h_aff_len] at hsum
  have hnn_k : (0 : ℝ) ≤ 20 * (K_c : ℝ) * √(n : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  have hm := mul_le_mul_of_nonneg_right (dTwo_le_three_sqrt hn4) hnn_k
  have heq : 3 * √(n : ℝ) * (20 * (K_c : ℝ) * √(n : ℝ)) = 60 * (K_c : ℝ) * (n : ℝ) := by
    linear_combination 60 * (K_c : ℝ) * hnsq
  linarith only [hsum, hm, heq, Nat.cast_nonneg (α := ℝ) K_c, Nat.cast_nonneg (α := ℝ) n]

private lemma kiltzBox_jwBoxBound_lt {n K_c : ℕ} {C_in : ℝ} (hn : 16 ≤ n) (hC : 1 ≤ C_in)
    (hK10 : 10 ≤ K_c) (hKc_bd : C_in + 20 ≤ (2 : ℝ) ^ (K_c - 10)) (inp : NodeInput)
    (h_aff_len : inp.affIntervals.length = dTwo n)
    (hmb : (inp.massBits : ℝ) ≤ 16 * (C_in + 20) * (n : ℝ))
    (hwinM : (inp.windowPrecM : ℝ) ≤ 1000 * (C_in + 20) * (n : ℝ) ^ 2)
    (hlogNG : (jwLogNG inp : ℝ) ≤ 100 * (K_c : ℝ) * (n : ℝ)) :
    2 * inp.jwBoxBound < 2 ^ ((2 * K_c + 90) * Nat.clog 2 n) := by
  have hn4 : 4 ≤ n := by omega
  have hcl4 : 4 ≤ Nat.clog 2 n := by simpa using Nat.clog_mono_right 2 (show 2 ^ 4 ≤ n by omega)
  have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_cl : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by exact_mod_cast Nat.le_pow_clog (by decide) n
  have hK_pow : (K_c : ℝ) ≤ (2 : ℝ) ^ (K_c - 10) * 1024 := by
    have h1 : (K_c : ℝ) ≤ (2 : ℝ) ^ K_c := by exact_mod_cast (Nat.lt_two_pow_self (n := K_c)).le
    have h2 : (2 : ℝ) ^ K_c = (2 : ℝ) ^ (K_c - 10) * 1024 := by
      rw [show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, ← pow_add]; congr 1; omega
    linarith only [h1, h2]
  have hLam : (jwLambda inp : ℝ) ≤ (2 : ℝ) ^ (K_c + 12) * (n : ℝ) ^ 2 := by
    unfold jwLambda; rw [h_aff_len]; push_cast
    have hd3 := dTwo_le_three_sqrt hn4
    have hsq_n0 : √(n : ℝ) ≤ (n : ℝ) := by nlinarith only [hnsq, hsq4]
    have hsq_n : √(n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hsq_n0, hsq4]
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn16]
    have h1 : (2 : ℝ) ^ (K_c + 12) = 4194304 * (2 : ℝ) ^ (K_c - 10) := by
      rw [show (4194304 : ℝ) = (2 : ℝ) ^ 22 by norm_num, ← pow_add]; congr 1; omega
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (K_c - 10) := one_le_pow₀ (by norm_num)
    rw [h1]
    have hA1 : 1000 * (C_in + 20) * (n : ℝ) ^ 2 ≤ 1000 * (2 : ℝ) ^ (K_c - 10) * (n : ℝ) ^ 2 := by nlinarith only [hKc_bd, sq_nonneg (n : ℝ)]
    have hA2 : 16 * (C_in + 20) * (n : ℝ) ≤ 16 * (2 : ℝ) ^ (K_c - 10) * (n : ℝ) ^ 2 := by nlinarith only [hKc_bd, hn_sq, hC]
    have hA3 : 100 * (K_c : ℝ) * (n : ℝ) ≤ 102400 * (2 : ℝ) ^ (K_c - 10) * (n : ℝ) ^ 2 := by nlinarith only [hK_pow, hn_sq, Nat.cast_nonneg (α := ℝ) K_c]
    nlinarith only [hwinM, hmb, hlogNG, hd3, hsq_n, hn_sq, hA1, hA2, hA3, hge1, hn16]
  have hR : (jwR inp : ℝ) ≤ (2 : ℝ) ^ (K_c + 27) * (n : ℝ) ^ 2 := by
    unfold jwR jwL0; rw [h_aff_len]; push_cast
    have hd3 := dTwo_le_three_sqrt hn4
    have hsq_n0 : √(n : ℝ) ≤ (n : ℝ) := by nlinarith only [hnsq, hsq4]
    have hsq_n : √(n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hsq_n0, hsq4]
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn16]
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (K_c + 12) := one_le_pow₀ (by norm_num)
    have h1 : (2 : ℝ) ^ (K_c + 27) = 32768 * (2 : ℝ) ^ (K_c + 12) := by
      rw [show (32768 : ℝ) = (2 : ℝ) ^ 15 by norm_num, ← pow_add]; congr 1; omega
    have hmb2 : 16 * (C_in + 20) * (n : ℝ) ≤ (2 : ℝ) ^ (K_c + 12) * (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ^ (K_c + 12) = 4194304 * (2 : ℝ) ^ (K_c - 10) := by
        rw [show (4194304 : ℝ) = (2 : ℝ) ^ 22 by norm_num, ← pow_add]; congr 1; omega
      rw [this]; nlinarith only [hKc_bd, hn_sq, hC]
    rw [h1]; nlinarith only [hLam, hmb, hmb2, hd3, hsq_n, hn_sq, hge1, hn16]
  have hJG : (jwJGrid inp : ℝ) ≤ (2 : ℝ) ^ (2 * K_c + 57) * (n : ℝ) ^ 4 := by
    unfold jwJGrid; push_cast
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2
    have h8 : (2 : ℝ) ^ (2 * K_c + 57) = 8 * ((2 : ℝ) ^ (K_c + 27)) ^ 2 := by
      rw [← pow_mul, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add]; congr 1; omega
    rw [h8]; nlinarith only [hsq]
  have hL1 : (jwL1 inp : ℝ) ≤ (2 : ℝ) ^ (2 * K_c + 65) * (n : ℝ) ^ 4 := by
    unfold jwL1 jwL0; rw [h_aff_len]; push_cast
    have hd_n : (dTwo n : ℝ) ≤ (n : ℝ) := by have := dTwo_le_three_sqrt hn4; nlinarith only [this, hnsq, hsq4]
    have hn4_ge : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn16]
      have h2 : (n : ℝ) ^ 2 * 1 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      linarith only [h2]
    have hmb_le : (inp.massBits : ℝ) ≤ (2 : ℝ) ^ (2 * K_c + 57) * (n : ℝ) ^ 4 := by
      have h2 : 16 * (2 : ℝ) ^ (K_c - 10) ≤ (2 : ℝ) ^ (2 * K_c + 57) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (n : ℝ) ≤ (n : ℝ) ^ 4 := (show (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith only [hn16]).trans hn4_ge
      have h16c : 16 * (C_in + 20) ≤ (2 : ℝ) ^ (2 * K_c + 57) := by linarith only [hKc_bd, h2]
      exact hmb.trans (mul_le_mul h16c h3 (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
    have hsz_tight : ((8 * jwJGrid inp).size : ℝ) ≤ (2 * (K_c : ℝ) + 61) + 4 * (Nat.clog 2 n : ℝ) := by
      have hlt : 8 * jwJGrid inp < 2 ^ (2 * K_c + 61 + 4 * Nat.clog 2 n) := by
        have hr : (8 * jwJGrid inp : ℝ) < (2 : ℝ) ^ (2 * K_c + 61 + 4 * Nat.clog 2 n) := by
          have h1' : (2 : ℝ) ^ (2 * K_c + 61 + 4 * Nat.clog 2 n) =
              2 * (8 * (2 : ℝ) ^ (2 * K_c + 57)) * ((2 : ℝ) ^ Nat.clog 2 n) ^ 4 := by
            rw [pow_add, ← pow_mul, mul_comm (Nat.clog 2 n) 4]
            congr 1
            have : (2 : ℝ) * (8 * (2 : ℝ) ^ (2 * K_c + 57)) = (2 : ℝ) ^ 4 * (2 : ℝ) ^ (2 * K_c + 57) := by ring
            rw [this, ← pow_add]; congr 1; omega
          have hn4' : (n : ℝ) ^ 4 ≤ ((2 : ℝ) ^ Nat.clog 2 n) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_cl 4
          have hpos : (0 : ℝ) < 8 * (2 : ℝ) ^ (2 * K_c + 57) * ((2 : ℝ) ^ Nat.clog 2 n) ^ 4 :=
            mul_pos (mul_pos (by norm_num) (pow_pos (by norm_num) _)) (pow_pos (pow_pos (by norm_num) _) _)
          have h8jg : 8 * (jwJGrid inp : ℝ) ≤ 8 * (2 : ℝ) ^ (2 * K_c + 57) * ((2 : ℝ) ^ Nat.clog 2 n) ^ 4 := by
            have ha : 8 * (jwJGrid inp : ℝ) ≤ 8 * ((2 : ℝ) ^ (2 * K_c + 57) * (n : ℝ) ^ 4) := by linarith only [hJG]
            have hb : 8 * (2 : ℝ) ^ (2 * K_c + 57) * (n : ℝ) ^ 4 ≤ 8 * (2 : ℝ) ^ (2 * K_c + 57) * ((2 : ℝ) ^ Nat.clog 2 n) ^ 4 :=
              mul_le_mul_of_nonneg_left hn4' (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
            linarith only [ha, hb]
          rw [h1']; linarith only [h8jg, hpos]
        exact_mod_cast hr
      exact_mod_cast Nat.size_le.mpr hlt
    have hcl_n : (Nat.clog 2 n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self (n := n)).le
    have hK_p : 2 * (K_c : ℝ) + 61 ≤ (2 : ℝ) ^ (2 * K_c + 57) := by
      have hnat : 2 * K_c + 61 ≤ 2 ^ (2 * K_c + 57) := by
        have h1 : 2 * K_c + 61 ≤ 2 ^ 10 * (2 * K_c + 1) := by omega
        have h2 : 2 * K_c + 1 ≤ 2 ^ (2 * K_c + 1) := (Nat.lt_two_pow_self).le
        calc 2 * K_c + 61 ≤ 2 ^ 10 * 2 ^ (2 * K_c + 1) := h1.trans (Nat.mul_le_mul_left _ h2)
          _ = 2 ^ (2 * K_c + 11) := by rw [← pow_add]; congr 1; omega
          _ ≤ 2 ^ (2 * K_c + 57) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast hnat
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * K_c + 57) := one_le_pow₀ (by norm_num)
    have hd_sz : (dTwo n : ℝ) * ((8 * jwJGrid inp).size : ℝ) ≤ 5 * (2 : ℝ) ^ (2 * K_c + 57) * (n : ℝ) ^ 2 := by
      have h1' : (2 * (K_c : ℝ) + 61) + 4 * (Nat.clog 2 n : ℝ) ≤ 5 * (2 : ℝ) ^ (2 * K_c + 57) * (n : ℝ) := by
        nlinarith only [hK_p, hcl_n, hn16, hge1]
      exact (mul_le_mul hd_n (hsz_tight.trans h1') (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
    have h65 : (2 : ℝ) ^ (2 * K_c + 65) = 256 * (2 : ℝ) ^ (2 * K_c + 57) := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, ← pow_add]; congr 1; omega
    have hK15 : 16384 * (2 : ℝ) ^ (K_c + 12) ≤ (2 : ℝ) ^ (2 * K_c + 57) := by
      rw [show (16384 : ℝ) = (2 : ℝ) ^ 14 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [h65]; nlinarith only [hLam, hK15, hmb_le, hd_sz, hn4_ge, hge1, hn16]
  have hjb : (2 * inp.jwBoxBound : ℝ) < (2 : ℝ) ^ ((2 * K_c + 90) * Nat.clog 2 n) := by
    have hjb_eq : inp.jwBoxBound = max (jwJGrid inp) (jwA inp + jwL1 inp) := jwBoxBound_eq inp
    rw [hjb_eq]; push_cast
    have hA_le : (jwA inp : ℝ) ≤ (2 : ℝ) ^ (2 * K_c + 68) * (n : ℝ) ^ 4 := by
      unfold jwA; push_cast
      have h68a : (2 : ℝ) ^ (2 * K_c + 68) = 2048 * (2 : ℝ) ^ (2 * K_c + 57) := by
        rw [show (2048 : ℝ) = (2 : ℝ) ^ 11 by norm_num, ← pow_add]; congr 1; omega
      have h68b : (2 : ℝ) ^ (2 * K_c + 65) = 256 * (2 : ℝ) ^ (2 * K_c + 57) := by
        rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, ← pow_add]; congr 1; omega
      rw [h68a]; rw [h68b] at hL1; nlinarith only [hJG, hL1]
    have hmax : (max (jwJGrid inp : ℝ) ((jwA inp : ℝ) + (jwL1 inp : ℝ))) ≤ (2 : ℝ) ^ (2 * K_c + 69) * (n : ℝ) ^ 4 := by
      have h57 : (2 : ℝ) ^ (2 * K_c + 57) ≤ (2 : ℝ) ^ (2 * K_c + 69) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h65 : (2 : ℝ) ^ (2 * K_c + 65) ≤ (2 : ℝ) ^ (2 * K_c + 68) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h69 : (2 : ℝ) ^ (2 * K_c + 69) = 2 * (2 : ℝ) ^ (2 * K_c + 68) := pow_succ' _ _
      refine max_le (hJG.trans (mul_le_mul_of_nonneg_right h57 (pow_nonneg (Nat.cast_nonneg _) 4))) ?_
      rw [h69]; nlinarith only [hA_le, hL1, h65, sq_nonneg ((n : ℝ) ^ 2)]
    have hexp : 2 * K_c + 71 + 4 * Nat.clog 2 n ≤ (2 * K_c + 90) * Nat.clog 2 n := by nlinarith only [hcl4]
    calc 2 * max (jwJGrid inp : ℝ) ((jwA inp : ℝ) + (jwL1 inp : ℝ))
        ≤ (2 : ℝ) ^ (2 * K_c + 70) * (n : ℝ) ^ 4 := by
          have h70 : (2 : ℝ) ^ (2 * K_c + 70) = 2 * (2 : ℝ) ^ (2 * K_c + 69) := pow_succ' _ _
          rw [h70]; nlinarith only [hmax]
      _ < (2 : ℝ) ^ (2 * K_c + 71) * ((2 : ℝ) ^ Nat.clog 2 n) ^ 4 := by
          have h1 : (2 : ℝ) ^ (2 * K_c + 70) < (2 : ℝ) ^ (2 * K_c + 71) :=
            pow_lt_pow_right₀ (by norm_num) (by omega)
          have h2 : (n : ℝ) ^ 4 ≤ ((2 : ℝ) ^ Nat.clog 2 n) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_cl 4
          have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (2 * K_c + 70) := pow_pos (by norm_num) _
          have hpos2 : (0 : ℝ) < ((2 : ℝ) ^ Nat.clog 2 n) ^ 4 := pow_pos (pow_pos (by norm_num) _) _
          exact (mul_le_mul_of_nonneg_left h2 hpos1.le).trans_lt (mul_lt_mul_of_pos_right h1 hpos2)
      _ = (2 : ℝ) ^ (2 * K_c + 71 + 4 * Nat.clog 2 n) := by rw [← pow_mul, mul_comm (Nat.clog 2 n) 4, ← pow_add]
      _ ≤ (2 : ℝ) ^ ((2 * K_c + 90) * Nat.clog 2 n) := pow_le_pow_right₀ (by norm_num) hexp
  exact_mod_cast hjb

private lemma padLen_of_requiredPadLen (raw : NodeInput) :
    let pLen := Sqrt12.NodeInputBridge.requiredPadLen raw
    let inp : NodeInput := { raw with padLen := pLen, pad := List.replicate pLen false }
    inp.padLen = max (2 ^ (4 * inp.maxGaussDim))
      (max inp.totalExpBound (max inp.dim (max inp.primeSearchLimit inp.jwBoxBound))) := rfl

theorem kiltzBox_jw_and_pad {n : ℕ} (hn : 16 ≤ n) {C_in : ℝ} {S : KiltzBoxSpec} {p e m : ℕ}
    {fRem : List ℕ} {bases : List BaseTermData} {totalExpBound : ℕ}
    (B : KiltzBoxInputBudget n C_in S p e m fRem bases totalExpBound) :
    let inp := buildKiltzNodeInput S p e m fRem bases totalExpBound
    let K_c := budgetLogConst C_in
    ((jwScaleRadices inp).prod : ℝ) ≤
      overheadTwo (4 * logb 2 (4 * (K_c : ℝ) + 60) + 16) n * (n : ℝ) ^ ((dTwo n : ℝ) / 2) ∧
    (inp.padLen : ℝ) ≤ overheadTwo (4 * C_in + 3800 + 256 * ((2 * K_c + 90 : ℕ) : ℝ)) n := by
  intro inp0 K_c
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  obtain ⟨_, _, _, hmb, hpsl⟩ := kiltzBox_valid_and_psl hn B
  obtain ⟨hwinM, hiv_fac, hjwScale⟩ := kiltzBox_window_and_scale hn B
  change (inp0.massBits : ℝ) ≤ 16 * (C_in + 20) * (n : ℝ) at hmb
  change (inp0.primeSearchLimit : ℝ) ≤ overheadTwo (4 * C_in + 60) n at hpsl
  change (inp0.windowPrecM : ℝ) ≤ 1000 * (C_in + 20) * (n : ℝ) ^ 2 at hwinM
  change (∀ iv ∈ inp0.affIntervals, ((1 + 2 * jwLevelAt inp0 iv.len : ℕ) : ℝ) ≤ (4 * (K_c : ℝ) + 60) * scale n) at hiv_fac
  change ((jwScaleRadices inp0).prod : ℝ) ≤
      overheadTwo (4 * logb 2 (4 * (K_c : ℝ) + 60) + 16) n * (n : ℝ) ^ ((dTwo n : ℝ) / 2) at hjwScale
  have hdim_le : (S.dim : ℝ) ≤ 15 * √(n : ℝ) := dim_kiltz_le_sqrt hn4 S B.hd B.hg
  have h_dim : inp0.dim = S.dim := rfl
  have h_teb : inp0.totalExpBound = totalExpBound := rfl
  have h_aff_len : inp0.affIntervals.length = dTwo n := by
    change S.kiltzAffIntervals.length = dTwo n; simp [KiltzBoxSpec.kiltzAffIntervals, B.hd]
  have h_pad : inp0.padLen = max (2 ^ (4 * inp0.maxGaussDim))
      (max inp0.totalExpBound (max inp0.dim (max inp0.primeSearchLimit inp0.jwBoxBound))) :=
    padLen_of_requiredPadLen (buildKiltzNodeInputRaw S p e m fRem bases totalExpBound)
  generalize heq : inp0 = inp at hmb hpsl hwinM hiv_fac hjwScale h_dim h_teb h_aff_len h_pad ⊢
  clear heq inp0
  have hK10 : 10 ≤ K_c := by dsimp only [K_c, budgetLogConst]; omega
  have hKc_bd : C_in + 20 ≤ (2 : ℝ) ^ (K_c - 10) := by
    have h1 : (⌈C_in⌉₊ + 20 : ℕ) ≤ 2 ^ Nat.clog 2 (⌈C_in⌉₊ + 20) := Nat.le_pow_clog (by decide) _
    have h2 : C_in + 20 ≤ ((⌈C_in⌉₊ + 20 : ℕ) : ℝ) := by push_cast; linarith only [Nat.le_ceil C_in]
    have h3 : ((2 ^ Nat.clog 2 (⌈C_in⌉₊ + 20) : ℕ) : ℝ) = (2 : ℝ) ^ (K_c - 10) := by
      dsimp only [K_c, budgetLogConst]; simp
    exact h2.trans ((by exact_mod_cast h1 : _ ≤ ((2 ^ Nat.clog 2 (⌈C_in⌉₊ + 20) : ℕ) : ℝ)).trans_eq h3)
  have hlogNG := kiltzBox_jwLogNG_le hn hK10 inp h_aff_len hiv_fac
  have hjwBox := kiltzBox_jwBoxBound_lt hn B.hC hK10 hKc_bd inp h_aff_len hmb hwinM hlogNG
  set C_p : ℝ := 4 * C_in + 3800 + 256 * ((2 * K_c + 90 : ℕ) : ℝ)
  have h1 : ((2 ^ (4 * inp.maxGaussDim) : ℕ) : ℝ) ≤ overheadTwo C_p n :=
    (kiltz_maxGaussDim_pow_le_overhead hn (by omega) inp (h_dim.symm ▸ hdim_le) (by rw [h_aff_len]) hjwBox).trans
      (overheadTwo_mono (by dsimp only [C_p]; linarith only [B.hC]))
  have h2 : (inp.totalExpBound : ℝ) ≤ overheadTwo C_p n :=
    (h_teb.symm ▸ B.hteb_ov).trans (overheadTwo_mono (by dsimp only [C_p]; linarith only [B.hC, Nat.cast_nonneg (α := ℝ) (2 * K_c + 90)]))
  have h3 : (inp.dim : ℝ) ≤ overheadTwo C_p n := by
    have : (inp.dim : ℝ) ≤ overheadTwo 10 n := poly_le_overheadTwo hn (by
      rw [h_dim]; have h1' : √(n : ℝ) ≤ (n : ℝ) := by nlinarith only [hnsq, hsq4]
      have : √(n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [h1', hsq4]
      linarith only [hdim_le, this])
    exact this.trans (overheadTwo_mono (by dsimp only [C_p]; linarith only [B.hC]))
  have h4 : (inp.primeSearchLimit : ℝ) ≤ overheadTwo C_p n :=
    hpsl.trans (overheadTwo_mono (by dsimp only [C_p]; linarith only [B.hC]))
  have h5 : (inp.jwBoxBound : ℝ) ≤ overheadTwo C_p n := by
    have hnat : inp.jwBoxBound ≤ 2 ^ ((2 * K_c + 90) * Nat.clog 2 n) := by omega
    have hr : (inp.jwBoxBound : ℝ) ≤ (2 : ℝ) ^ (((2 * K_c + 90) * Nat.clog 2 n : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hnat
    refine hr.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hlog1 : (1 : ℝ) ≤ logb 2 (n : ℝ) := log₂_ge_one hn1
    have hcl_le_2l : (Nat.clog 2 n : ℝ) ≤ 2 * logb 2 (n : ℝ) := by
      have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self (by decide) hn1
      have h1' : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < logb 2 (n : ℝ) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast]; exact_mod_cast hlt
      rw [Nat.cast_sub (Nat.clog_pos (by decide) hn1), Nat.cast_one] at h1'; linarith only [h1', hlog1]
    have hcl_sq : (Nat.clog 2 n : ℝ) ≤ 8 * √(n : ℝ) := by linarith only [hcl_le_2l, log₂_le_four_sqrt n]
    dsimp only [C_p]; push_cast
    have hm := mul_le_mul_of_nonneg_left hcl_sq (Nat.cast_nonneg (α := ℝ) (2 * K_c + 90))
    push_cast at hm; nlinarith only [hm, hsq4, B.hC]
  exact ⟨hjwScale, by rw [h_pad]; simp only [Nat.cast_max]; exact max_le h1 (max_le h2 (max_le h3 (max_le h4 h5)))⟩

end LHalf2.ExactSumTM
