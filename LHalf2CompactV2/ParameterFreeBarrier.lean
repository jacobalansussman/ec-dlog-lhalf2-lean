import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Track 3 (Theorem E'): Parameter-Free 256-Bit Barrier, NIST P-384 Barrier,
# Lattice-Level Determinant Lower Bound & 1024-Bit Crossover

1. `secp256k1_zero_lat_gt_128`: Parameter-free (`c_lat = 0`) 256-bit barrier (`> 128` ∀ `d ≥ 1`).
2. `p384_fwht_gt_192`, `p384_fwht_discounted_gt_192`, `p384_rank2s_gt_220`: NIST P-384 barriers.
3. `lattice_level_determinant_lb`, `lattice_rank_ge_two_m`: Exact integral lattice level bounds.
4. `bit1024_fwht_beats_pollard`: 1024-bit crossover (`fwhtRankSLogCost 1024 14 < 380`).
-/

namespace LHalf2CompactV2.ParameterFreeBarrier

open Real

/-- Parameter-free (`c_lat = 0`) log₂-cost lower bound (tail floor `8`, Chebyshev/precision `18`). -/
noncomputable def zeroLatLogCost (n : ℕ) (d : ℕ) : ℝ :=
  2 * ((n : ℝ) / (d : ℝ)) + (d : ℝ) * Real.logb 2 (8 + 2 * ((n : ℝ) / (d : ℝ))) + 18

/-- Rank-`s = 3d` FWHT log₂-cost (`zeroLatLogCost` + `log₂(3d · 2^(3d)) = 3d + log₂(3d)`). -/
noncomputable def fwhtRankSLogCost (n : ℕ) (d : ℕ) : ℝ :=
  zeroLatLogCost n d + 3 * (d : ℝ) + Real.logb 2 (3 * (d : ℝ))

/-- Rank-`2s = 6d` FWHT log₂-cost (`zeroLatLogCost` + `log₂(6d · 2^(6d)) = 6d + log₂(6d)`). -/
noncomputable def fwhtRank2SLogCost (n : ℕ) (d : ℕ) : ℝ :=
  zeroLatLogCost n d + 6 * (d : ℝ) + Real.logb 2 (6 * (d : ℝ))

private lemma logb_two_two : Real.logb 2 2 = 1 := by
  rw [← Real.log_div_log, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

private lemma div_le_logb_two_of_pow_le {x : ℝ} {p q : ℕ} (hq : 0 < q)
    (h : (2 : ℝ) ^ p ≤ x ^ q) : (p : ℝ) / (q : ℝ) ≤ Real.logb 2 x := by
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h
  rw [Real.logb_pow, Real.logb_pow, logb_two_two, mul_one] at hlog
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < q)).mpr (by linarith only [hlog])

private lemma tail_log_lb {n d b p q : ℕ} (hd : 1 ≤ d) (hdb : d ≤ b) (hq : 0 < q)
    (hpow : (2 : ℝ) ^ p ≤ (8 + 2 * ((n : ℝ) / (b : ℝ))) ^ q) :
    (p : ℝ) / (q : ℝ) ≤ Real.logb 2 (8 + 2 * ((n : ℝ) / (d : ℝ))) := by
  have hdiv : (n : ℝ) / (b : ℝ) ≤ (n : ℝ) / (d : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by exact_mod_cast hd) (by exact_mod_cast hdb)
  exact div_le_logb_two_of_pow_le hq
    (hpow.trans (pow_le_pow_left₀ (by positivity) (by linarith only [hdiv]) q))

private lemma tail_log_ge_three {n d : ℕ} (hd : 1 ≤ d) :
    (3 : ℝ) ≤ Real.logb 2 (8 + 2 * ((n : ℝ) / (d : ℝ))) := by
  have h : (2 : ℝ) ^ 3 ≤ (8 + 2 * ((n : ℝ) / (d : ℝ))) ^ 1 := by
    have : 0 ≤ 2 * ((n : ℝ) / (d : ℝ)) := by positivity
    norm_num; linarith only [this]
  simpa using div_le_logb_two_of_pow_le (p := 3) (q := 1) (by decide) h

private lemma cost_of_quad {n d : ℕ} {T a L C E : ℝ} (hd : 1 ≤ d)
    (hL : L ≤ Real.logb 2 (8 + 2 * ((n : ℝ) / (d : ℝ)))) (hC : C ≤ E)
    (hquad : (T - 18 - C) * (d : ℝ) < 2 * (n : ℝ) + (L + a) * (d : ℝ) ^ 2) :
    T < zeroLatLogCost n d + a * (d : ℝ) + E := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hmul : (d : ℝ) * L ≤ (d : ℝ) * Real.logb 2 (8 + 2 * ((n : ℝ) / (d : ℝ))) :=
    mul_le_mul_of_nonneg_left hL hd_pos.le
  have hdiv : T - 18 - C < 2 * ((n : ℝ) / (d : ℝ)) + (d : ℝ) * L + a * (d : ℝ) := by
    have heq : (2 * ((n : ℝ) / (d : ℝ)) + (d : ℝ) * L + a * (d : ℝ)) * (d : ℝ) =
        2 * (n : ℝ) + (L + a) * (d : ℝ) ^ 2 := by field_simp; ring
    nlinarith only [hquad, heq, hd_pos]
  unfold zeroLatLogCost; linarith only [hdiv, hmul, hC]

private lemma logb_disc_lb {d a p q : ℕ} (hd : 1 ≤ d) (ha : a ≤ d) (hq : 0 < q)
    (h1 : (2 : ℝ) ^ p ≤ (3 * (a : ℝ) ^ 2 / 16) ^ q) (h2 : (2 : ℝ) ^ p ≤ (3 * (a : ℝ)) ^ q) :
    (p : ℝ) / (q : ℝ) ≤ Real.logb 2 (3 * (d : ℝ)) + min 0 (Real.logb 2 ((d : ℝ) / 16)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have ha' : (a : ℝ) ≤ d := by exact_mod_cast ha
  have hmul : Real.logb 2 (3 * (d : ℝ)) + Real.logb 2 ((d : ℝ) / 16) =
      Real.logb 2 (3 * (d : ℝ) ^ 2 / 16) := by
    rw [← Real.logb_mul (by positivity) (by positivity)]; congr 1; ring
  have hle1 : 3 * (a : ℝ) ^ 2 / 16 ≤ 3 * (d : ℝ) ^ 2 / 16 := by nlinarith only [ha', hd_pos]
  have hle2 : 3 * (a : ℝ) ≤ 3 * (d : ℝ) := by linarith only [ha']
  rcases le_total 0 (Real.logb 2 ((d : ℝ) / 16)) with h0 | h0
  · rw [min_eq_left h0, add_zero]
    exact div_le_logb_two_of_pow_le hq (h2.trans (pow_le_pow_left₀ (by positivity) hle2 q))
  · rw [min_eq_right h0, hmul]
    exact div_le_logb_two_of_pow_le hq (h1.trans (pow_le_pow_left₀ (by positivity) hle1 q))

private lemma logb_disc_ge_neg3 {d : ℕ} (hd : 1 ≤ d) :
    (-3 : ℝ) ≤ Real.logb 2 (3 * (d : ℝ)) + min 0 (Real.logb 2 ((d : ℝ) / 16)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (1 : ℝ) ≤ Real.logb 2 (3 * (d : ℝ)) := by
    simpa using div_le_logb_two_of_pow_le (p := 1) (q := 1) (by decide)
      (by norm_num; linarith only [hd1] : (2 : ℝ) ^ 1 ≤ (3 * (d : ℝ)) ^ 1)
  have h2 : (-4 : ℝ) ≤ Real.logb 2 ((d : ℝ) / 16) := by
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 16)
      (by linarith only [hd1] : (1 : ℝ) / 16 ≤ (d : ℝ) / 16)
    have h16 : Real.logb 2 ((1 : ℝ) / 16) = -4 := by
      rw [one_div, Real.logb_inv, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
        Real.logb_pow, logb_two_two]; norm_num
    linarith only [hlog, h16]
  have hmin : (-4 : ℝ) ≤ min 0 (Real.logb 2 ((d : ℝ) / 16)) := le_min (by norm_num) h2
  linarith only [h1, hmin]

private lemma zeroLat_case {d : ℕ} (b p q : ℕ) (hd : 1 ≤ d) (hdb : d ≤ b) (hq : 0 < q := by decide)
    (hpow : (2 : ℝ) ^ p ≤ (8 + 2 * ((256 : ℝ) / (b : ℝ))) ^ q := by norm_num)
    (hquad : 110 * (d : ℝ) < 512 + ((p : ℝ) / (q : ℝ)) * (d : ℝ) ^ 2) :
    128 < zeroLatLogCost 256 d := by
  have h := cost_of_quad (n := 256) (T := 128) (a := 0) (C := 0) (E := 0) hd
    (tail_log_lb hd hdb hq hpow) le_rfl (by norm_num at hquad ⊢; linarith only [hquad])
  linarith only [h]

/-- **Theorem E'-1 (Parameter-Free 256-Bit Barrier, `c_lat = 0`):**
For `n = 256` (secp256k1), even with ZERO lattice cost, `128 < zeroLatLogCost 256 d` ∀ `d ≥ 1`. -/
theorem secp256k1_zero_lat_gt_128 {d : ℕ} (hd : 1 ≤ d) : 128 < zeroLatLogCost 256 d := by
  by_cases h9 : d ≤ 9
  · exact zeroLat_case 9 6 1 hd h9 (hquad := by nlinarith only [sq_nonneg ((d : ℝ) - 55 / 6)])
  · by_cases h10 : d = 10
    · subst h10; exact zeroLat_case 10 100 17 hd le_rfl (hquad := by norm_num)
    · by_cases h11 : d = 11
      · subst h11; exact zeroLat_case 11 75 13 hd le_rfl (hquad := by norm_num)
      · by_cases h12 : d = 12
        · subst h12; exact zeroLat_case 12 45 8 hd le_rfl (hquad := by norm_num)
        · by_cases h13 : d = 13
          · subst h13; exact zeroLat_case 13 11 2 hd le_rfl (hquad := by norm_num)
          · by_cases h15 : d ≤ 15
            · have hlo : (14 : ℝ) ≤ d := by exact_mod_cast (show 14 ≤ d by omega)
              exact zeroLat_case 15 21 4 hd h15 (hquad := by nlinarith only [hlo, sq_nonneg ((d : ℝ) - 14)])
            · by_cases h21 : d ≤ 21
              · have hlo : (16 : ℝ) ≤ d := by exact_mod_cast (show 16 ≤ d by omega)
                exact zeroLat_case 21 5 1 hd h21 (hquad := by nlinarith only [hlo, sq_nonneg ((d : ℝ) - 16)])
              · by_cases h36 : d ≤ 36
                · have hlo : (22 : ℝ) ≤ d := by exact_mod_cast (show 22 ≤ d by omega)
                  exact zeroLat_case 36 4 1 hd h36 (hquad := by nlinarith only [hlo, sq_nonneg ((d : ℝ) - 22)])
                · have hlo : (37 : ℝ) ≤ d := by exact_mod_cast (show 37 ≤ d by omega)
                  have h := cost_of_quad (n := 256) (T := 128) (a := 0) (C := 0) (E := 0) hd
                    (tail_log_ge_three hd) le_rfl (by norm_num; nlinarith only [hlo, sq_nonneg ((d : ℝ) - 37)])
                  linarith only [h]

private lemma p384_s_case {d : ℕ} (a b p q p' q' : ℕ) (hd : 1 ≤ d) (ha : a ≤ d) (hdb : d ≤ b)
    (hq : 0 < q := by decide) (hq' : 0 < q' := by decide)
    (hpow : (2 : ℝ) ^ p ≤ (8 + 2 * ((384 : ℝ) / (b : ℝ))) ^ q := by norm_num)
    (h1 : (2 : ℝ) ^ p' ≤ (3 * (a : ℝ) ^ 2 / 16) ^ q' := by norm_num)
    (h2 : (2 : ℝ) ^ p' ≤ (3 * (a : ℝ)) ^ q' := by norm_num)
    (hquad : (174 - (p' : ℝ) / (q' : ℝ)) * (d : ℝ) < 768 + ((p : ℝ) / (q : ℝ) + 3) * (d : ℝ) ^ 2) :
    192 < fwhtRankSLogCost 384 d + min 0 (Real.logb 2 ((d : ℝ) / 16)) := by
  have h := cost_of_quad (n := 384) (T := 192) (a := 3) hd
    (tail_log_lb hd hdb hq hpow) (logb_disc_lb hd ha hq' h1 h2)
    (by norm_num at hquad ⊢; linarith only [hquad])
  unfold fwhtRankSLogCost; linarith only [h]

private lemma p384_fwht_min_disc_gt_192 {d : ℕ} (hd : 1 ≤ d) :
    192 < fwhtRankSLogCost 384 d + min 0 (Real.logb 2 ((d : ℝ) / 16)) := by
  by_cases h6 : d ≤ 6
  · have hhi : (d : ℝ) ≤ 6 := by exact_mod_cast h6
    have h := cost_of_quad (n := 384) (T := 192) (a := 3) hd
      (tail_log_lb (b := 6) (p := 7) (q := 1) hd h6 (by decide) (by norm_num))
      (logb_disc_ge_neg3 hd) (by norm_num; nlinarith only [hhi, sq_nonneg ((d : ℝ) - 6)])
    unfold fwhtRankSLogCost; linarith only [h]
  · by_cases h7 : d = 7
    · subst h7; exact p384_s_case 7 7 6 1 3 1 hd le_rfl le_rfl (hquad := by norm_num)
    · by_cases h9 : d ≤ 9
      · exact p384_s_case 8 9 13 2 7 2 hd (by omega) h9 (hquad := by nlinarith only [sq_nonneg ((d : ℝ) - 341 / 38)])
      · by_cases h10 : d = 10
        · subst h10; exact p384_s_case 10 10 19 3 4 1 hd le_rfl le_rfl (hquad := by norm_num)
        · by_cases h11 : d = 11
          · subst h11; exact p384_s_case 11 11 25 4 4 1 hd le_rfl le_rfl (hquad := by norm_num)
          · by_cases h13 : d ≤ 13
            · have hlo : (12 : ℝ) ≤ d := by exact_mod_cast (show 12 ≤ d by omega)
              exact p384_s_case 12 13 6 1 4 1 hd (by omega) h13 (hquad := by nlinarith only [hlo, sq_nonneg ((d : ℝ) - 12)])
            · by_cases h16 : d ≤ 16
              · have hlo : (14 : ℝ) ≤ d := by exact_mod_cast (show 14 ≤ d by omega)
                exact p384_s_case 14 16 11 2 5 1 hd (by omega) h16 (hquad := by nlinarith only [hlo, sq_nonneg ((d : ℝ) - 14)])
              · by_cases h28 : d ≤ 28
                · have hlo : (17 : ℝ) ≤ d := by exact_mod_cast (show 17 ≤ d by omega)
                  exact p384_s_case 17 28 5 1 5 1 hd (by omega) h28 (hquad := by nlinarith only [hlo, sq_nonneg ((d : ℝ) - 17)])
                · have hlo : (29 : ℝ) ≤ d := by exact_mod_cast (show 29 ≤ d by omega)
                  have h := cost_of_quad (n := 384) (T := 192) (a := 3) hd (tail_log_ge_three hd)
                    (logb_disc_lb (a := 29) (p := 5) (q := 1) hd (by omega) (by decide) (by norm_num) (by norm_num))
                    (by norm_num; nlinarith only [hlo, sq_nonneg ((d : ℝ) - 29)])
                  unfold fwhtRankSLogCost; linarith only [h]

/-- **Theorem E'-2a (NIST P-384 Rank-`s` FWHT Barrier):** `192 < fwhtRankSLogCost 384 d` ∀ `d ≥ 1`. -/
theorem p384_fwht_gt_192 {d : ℕ} (hd : 1 ≤ d) : 192 < fwhtRankSLogCost 384 d := by
  have h := p384_fwht_min_disc_gt_192 hd; have hm := min_le_left (0 : ℝ) (Real.logb 2 ((d : ℝ) / 16))
  linarith only [h, hm]

/-- **Theorem E'-2b (NIST P-384 Discounted Rank-`s` FWHT Barrier):**
Even with Theorem A's `d / 16` discount (`+ log₂(d / 16)`), every `d ≥ 1` strictly exceeds `192`. -/
theorem p384_fwht_discounted_gt_192 {d : ℕ} (hd : 1 ≤ d) :
    192 < fwhtRankSLogCost 384 d + Real.logb 2 ((d : ℝ) / 16) := by
  have h := p384_fwht_min_disc_gt_192 hd; have hm := min_le_right (0 : ℝ) (Real.logb 2 ((d : ℝ) / 16))
  linarith only [h, hm]

private lemma logb_6d_lb {d a p q : ℕ} (ha : a ≤ d) (hq : 0 < q)
    (h : (2 : ℝ) ^ p ≤ (6 * (a : ℝ)) ^ q) : (p : ℝ) / (q : ℝ) ≤ Real.logb 2 (6 * (d : ℝ)) := by
  have ha' : (a : ℝ) ≤ d := by exact_mod_cast ha
  exact div_le_logb_two_of_pow_le hq (h.trans (pow_le_pow_left₀ (by positivity) (by linarith only [ha']) q))

private lemma p384_2s_case {d : ℕ} (a b p q p' q' : ℕ) (hd : 1 ≤ d) (ha : a ≤ d) (hdb : d ≤ b)
    (hq : 0 < q := by decide) (hq' : 0 < q' := by decide)
    (hpow : (2 : ℝ) ^ p ≤ (8 + 2 * ((384 : ℝ) / (b : ℝ))) ^ q := by norm_num)
    (h6 : (2 : ℝ) ^ p' ≤ (6 * (a : ℝ)) ^ q' := by norm_num)
    (hquad : (202 - (p' : ℝ) / (q' : ℝ)) * (d : ℝ) < 768 + ((p : ℝ) / (q : ℝ) + 6) * (d : ℝ) ^ 2) :
    220 < fwhtRank2SLogCost 384 d := by
  unfold fwhtRank2SLogCost
  exact cost_of_quad hd (tail_log_lb hd hdb hq hpow) (logb_6d_lb ha hq' h6)
    (by norm_num at hquad ⊢; linarith only [hquad])

/-- **Theorem E'-2c (NIST P-384 Rank-`2s` FWHT Barrier):** `220 < fwhtRank2SLogCost 384 d` ∀ `d ≥ 1`. -/
theorem p384_rank2s_gt_220 {d : ℕ} (hd : 1 ≤ d) : 220 < fwhtRank2SLogCost 384 d := by
  by_cases h6 : d ≤ 6
  · have hhi : (d : ℝ) ≤ 6 := by exact_mod_cast h6
    exact p384_2s_case 1 6 7 1 2 1 hd hd h6 (hquad := by nlinarith only [hhi, sq_nonneg ((d : ℝ) - 6)])
  · by_cases h8 : d ≤ 8
    · exact p384_2s_case 7 8 20 3 5 1 hd (by omega) h8 (hquad := by nlinarith only [sq_nonneg ((d : ℝ) - 591 / 76)])
    · by_cases h9 : d = 9
      · subst h9; exact p384_2s_case 9 9 13 2 11 2 hd le_rfl le_rfl (hquad := by norm_num)
      · by_cases h12 : d ≤ 12
        · have hlo : (10 : ℝ) ≤ d := by exact_mod_cast (show 10 ≤ d by omega)
          exact p384_2s_case 10 12 6 1 11 2 hd (by omega) h12 (hquad := by nlinarith only [hlo, sq_nonneg ((d : ℝ) - 10)])
        · by_cases h21 : d ≤ 21
          · have hlo : (13 : ℝ) ≤ d := by exact_mod_cast (show 13 ≤ d by omega)
            exact p384_2s_case 13 21 5 1 6 1 hd (by omega) h21 (hquad := by nlinarith only [hlo, sq_nonneg ((d : ℝ) - 13)])
          · have hlo : (22 : ℝ) ≤ d := by exact_mod_cast (show 22 ≤ d by omega)
            unfold fwhtRank2SLogCost
            exact cost_of_quad hd (tail_log_ge_three hd)
              (logb_6d_lb (a := 22) (p := 6) (q := 1) (by omega) (by decide) (by norm_num))
              (by norm_num; nlinarith only [hlo, sq_nonneg ((d : ℝ) - 22)])

/-- **Theorem E'-3 (Exact Integral Lattice Level Determinant Lower Bound):**
If `G * H = N₀ • 1` over `ℤ`, `B^(2m) ≤ det G`, and `B ∣ N₀`, then `B ≤ N₀` and `B^(2m) ≤ N₀^k`. -/
theorem lattice_level_determinant_lb {k B m N₀ : ℕ} (hB : 1 ≤ B) (hN : 1 ≤ N₀)
    (G H : Matrix (Fin k) (Fin k) ℤ) (hGH : G * H = (N₀ : ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ))
    (hdet : (B : ℤ) ^ (2 * m) ≤ G.det) (hdvd : B ∣ N₀) : B ≤ N₀ ∧ B ^ (2 * m) ≤ N₀ ^ k := by
  refine ⟨Nat.le_of_dvd (by omega) hdvd, ?_⟩
  have hmul : G.det * H.det = (N₀ : ℤ) ^ k := by
    have h := congr_arg Matrix.det hGH
    rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at h; exact h
  have hG_pos : (0 : ℤ) < G.det := lt_of_lt_of_le (pow_pos (by omega : (0 : ℤ) < B) (2 * m)) hdet
  have hH_pos : (0 : ℤ) < H.det :=
    pos_of_mul_pos_right (hmul.symm ▸ pow_pos (by omega : (0 : ℤ) < N₀) k) hG_pos.le
  have hG_le : G.det ≤ (N₀ : ℤ) ^ k := by
    calc G.det = G.det * 1 := (mul_one _).symm
      _ ≤ G.det * H.det := mul_le_mul_of_nonneg_left (by omega : 1 ≤ H.det) hG_pos.le
      _ = (N₀ : ℤ) ^ k := hmul
  exact Int.ofNat_le.mp (by push_cast; exact hdet.trans hG_le)

/-- **Corollary (`lattice_rank_ge_two_m`):** If `B ≥ 2` and `N₀ ≤ B`, then `2 * m ≤ k`. -/
theorem lattice_rank_ge_two_m {k B m N₀ : ℕ} (hB : 2 ≤ B) (hN : 1 ≤ N₀) (hNB : N₀ ≤ B)
    (G H : Matrix (Fin k) (Fin k) ℤ) (hGH : G * H = (N₀ : ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ))
    (hdet : (B : ℤ) ^ (2 * m) ≤ G.det) (hdvd : B ∣ N₀) : 2 * m ≤ k := by
  have ⟨_, hpow⟩ := lattice_level_determinant_lb (by omega) hN G H hGH hdet hdvd
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < B)).mp (hpow.trans (Nat.pow_le_pow_left hNB k))

/-- **Theorem E'-4 (1024-Bit Crossover):** At `n = 1024, d = 14`, `fwhtRankSLogCost 1024 14 < 380`. -/
theorem bit1024_fwht_beats_pollard : fwhtRankSLogCost 1024 14 < 380 := by
  have h1 : Real.logb 2 (8 + 2 * ((1024 : ℝ) / (14 : ℝ))) ≤ 8 := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (by norm_num : 8 + 2 * ((1024 : ℝ) / (14 : ℝ)) ≤ (2 : ℝ) ^ (8 : ℕ))
    rw [Real.logb_pow, logb_two_two] at h; norm_num at h ⊢; exact h
  have h2 : Real.logb 2 (3 * (14 : ℝ)) ≤ 6 := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (by norm_num : 3 * (14 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ))
    rw [Real.logb_pow, logb_two_two] at h; norm_num at h ⊢; exact h
  unfold fwhtRankSLogCost zeroLatLogCost; norm_num at h1 h2 ⊢; linarith only [h1, h2]

end LHalf2CompactV2.ParameterFreeBarrier
