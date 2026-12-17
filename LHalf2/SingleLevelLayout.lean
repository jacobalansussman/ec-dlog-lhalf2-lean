import LHalf2.SingleLevelLayout_P3
import LHalf2.RateTwo
import Sqrt12.NodeEval

/-!
# Kiltz Single-Level Layout & The `Y^2` Frequency Theorem (`SingleLevelLayout`)

Composes `SingleLevelLayout_P1`/`P2`/`P3` with `LHalf2.RateTwo`:
1. Kiltz Section 2 parameter bounds (`dTwo_le_three_sqrt`, `gTwo_le_two_sqrt_clog`,
   `gTwo_mul_clog_le_sqrt`, `BTwo_le_overhead`, `topBall_cutoff_le_overhead`, `dim_kiltz_le_sqrt`).
2. **`kiltz_freq_prod_le_overhead_Y2`**: proves the product of frequency sizes over the
   `gTwo n + 1` tables of `S.kiltzQuadTables M₀` is bounded by
   `overheadTwo (C_v + 230) n * (YTwo n : ℝ) ^ 2` — reducing `Y^4` to `Y^2`!
-/

namespace LHalf2.SingleLevelLayout

open Finset BigOperators Real
open Sqrt12.NodeTypes Sqrt12.ModularShell Sqrt12.NodeEval
open LHalf2.BoxPartition LHalf2.RateTwo

theorem dTwo_le_three_sqrt {n : ℕ} (hn : 4 ≤ n) : (dTwo n : ℝ) ≤ 3 * √(n : ℝ) := by
  have hcl : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast Nat.clog_pos (by decide) (by omega : 1 < n)
  have hraw : ECIdentity.Rate.raw n ≤ √(n : ℝ) :=
    Real.sqrt_le_sqrt (div_le_self (by positivity) hcl)
  have h1 : (dTwo n : ℝ) < 2 * ECIdentity.Rate.raw n + 1 :=
    Nat.ceil_lt_add_one (by unfold ECIdentity.Rate.raw; positivity)
  have hsq : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  linarith only [h1, hraw, hsq]

theorem gTwo_le_two_sqrt_clog {n : ℕ} (hn : 4 ≤ n) :
    (gTwo n : ℝ) ≤ 2 * √(Nat.clog 2 n : ℝ) := by
  have hn1 : 1 < n := by omega
  have hcl_pos : (0 : ℝ) < (Nat.clog 2 n : ℝ) := by exact_mod_cast Nat.clog_pos (by decide) hn1
  have hsq_cl : (1 : ℝ) ≤ √(Nat.clog 2 n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.clog_pos (by decide) hn1)
  have hsqn : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have ha_le : (aTwo n : ℝ) ≤ 2 * √(n : ℝ) := by
    have := Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))
    unfold aTwo ECIdentity.Rate.smallDim; linarith only [this, hsqn]
  have hd_ge : 2 * √((n : ℝ) / (Nat.clog 2 n : ℝ)) ≤ (dTwo n : ℝ) :=
    Nat.le_ceil (2 * ECIdentity.Rate.raw n)
  have hd_pos : (0 : ℝ) < (dTwo n : ℝ) := by exact_mod_cast tuning_two.dim_pos hn1
  have hratio : (aTwo n : ℝ) / (dTwo n : ℝ) ≤ √(Nat.clog 2 n : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    calc (aTwo n : ℝ) ≤ 2 * √(n : ℝ) := ha_le
      _ = √(Nat.clog 2 n : ℝ) * (2 * √((n : ℝ) / (Nat.clog 2 n : ℝ))) := by
          rw [Real.sqrt_div (by positivity)]; field_simp [hcl_pos.ne']
      _ ≤ √(Nat.clog 2 n : ℝ) * (dTwo n : ℝ) := mul_le_mul_of_nonneg_left hd_ge (Real.sqrt_nonneg _)
  have hg_lt : (gTwo n : ℝ) < (aTwo n : ℝ) / (dTwo n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [hg_lt, hratio, hsq_cl]

theorem gTwo_mul_clog_le_sqrt {n : ℕ} (hn : 4 ≤ n) :
    (gTwo n : ℝ) * (Nat.clog 2 n : ℝ) ≤ 54 * √(n : ℝ) := by
  have hg := gTwo_le_two_sqrt_clog hn
  have hcm := clog_mul_sqrt_clog_le hn
  have h1 := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n))
  linarith only [h1, hcm]

theorem BTwo_le_overhead {n : ℕ} (hn : 1 < n) : (BTwo n : ℝ) ≤ (2 : ℝ) ^ (√(n : ℝ) + 3) := by
  have ha_ge : √(n : ℝ) ≤ (aTwo n : ℝ) := Nat.le_ceil _
  have hap := aTwo_pos hn
  have hratio : (n : ℝ) / (aTwo n : ℝ) ≤ √(n : ℝ) := by
    rw [div_le_iff₀ hap]
    exact (Real.mul_self_sqrt (by positivity : 0 ≤ (n : ℝ))).symm.le.trans
      (mul_le_mul_of_nonneg_left ha_ge (Real.sqrt_nonneg _))
  have hsb := (small_bounds_two hn).2
  have hpos : (0 : ℝ) < (BTwo n : ℝ) := by unfold BTwo; positivity
  rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hpos]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsb, hratio])

theorem dim_kiltz_le_sqrt {n : ℕ} (hn : 4 ≤ n) (S : KiltzBoxSpec)
    (hd : S.d = dTwo n) (hg : S.g = gTwo n) : (S.dim : ℝ) ≤ 15 * √(n : ℝ) := by
  have hn1 : 1 < n := by omega
  have hsq2 : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have ha_le : (aTwo n : ℝ) ≤ 2 * √(n : ℝ) := by
    have := Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))
    unfold aTwo ECIdentity.Rate.smallDim; linarith only [this, hsq2]
  have hd_le := dTwo_le_three_sqrt hn
  have hd_pos : (0 : ℝ) < (dTwo n : ℝ) := by exact_mod_cast tuning_two.dim_pos hn1
  have hgd : (dTwo n : ℝ) * (gTwo n : ℝ) ≤ (aTwo n : ℝ) + (dTwo n : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (by positivity : 0 ≤ (aTwo n : ℝ) / dTwo n)) hd_pos
    rw [mul_add, mul_div_cancel₀ _ hd_pos.ne', mul_one] at h1
    exact h1.le
  unfold KiltzBoxSpec.dim; rw [hd, hg]; push_cast; linarith only [hgd, ha_le, hd_le]

theorem topBall_cutoff_le_overhead {n : ℕ} (hn : 16 ≤ n) :
    ((dTwo n * topRadius (ATwo n) (dTwo n) ^ 2 + 1 : ℕ) : ℝ) ≤ overheadTwo 15 n := by
  have hn1 : 1 < n := by omega
  have hd1 : 1 ≤ dTwo n := tuning_two.dim_pos hn1
  have hA1 : 1 ≤ ATwo n := by unfold ATwo; exact Nat.one_le_two_pow
  have hA2_pos : 0 < ATwo n ^ 2 := by positivity
  have hH_le : shellCutoff (ATwo n) (dTwo n) ≤ 2 * dTwo n * BTwo n ^ 2 := by
    unfold shellCutoff
    have hB : ATwo n ^ 2 + 1 = BTwo n := rfl
    rw [hB, Nat.div_le_iff_le_mul_add_pred (by decide)]
    have e1 : dTwo n * (4 * BTwo n) ^ 2 = 16 * (dTwo n * BTwo n ^ 2) := by ring
    have e2 : 2 * dTwo n * BTwo n ^ 2 * 12 = 24 * (dTwo n * BTwo n ^ 2) := by ring
    omega
  have hsqrtH : Nat.sqrt (shellCutoff (ATwo n) (dTwo n)) ≤ 2 * dTwo n * BTwo n := by
    have hsq : shellCutoff (ATwo n) (dTwo n) ≤ (2 * dTwo n * BTwo n) * (2 * dTwo n * BTwo n) := by
      have : 2 * dTwo n ≤ 4 * dTwo n ^ 2 := by nlinarith only [hd1]
      nlinarith only [hH_le, this, sq_nonneg (BTwo n)]
    exact (Nat.sqrt_le_sqrt hsq).trans_eq (Nat.sqrt_eq _)
  have hB_le_2A2 : BTwo n ≤ 2 * ATwo n ^ 2 := by unfold BTwo; nlinarith only [hA1]
  have hrad : topRadius (ATwo n) (dTwo n) ≤ 10 * dTwo n * ATwo n := by
    unfold topRadius
    have hnum : (1 + ATwo n) * Nat.sqrt (shellCutoff (ATwo n) (dTwo n)) + (ATwo n ^ 2 - 1) ≤
        (8 * dTwo n * ATwo n + 1) * ATwo n ^ 2 := by
      have h1 : Nat.sqrt (shellCutoff (ATwo n) (dTwo n)) ≤ 4 * dTwo n * ATwo n ^ 2 :=
        hsqrtH.trans (by nlinarith only [hB_le_2A2])
      have h2 : (1 + ATwo n) * Nat.sqrt (shellCutoff (ATwo n) (dTwo n)) ≤
          (1 + ATwo n) * (4 * dTwo n * ATwo n ^ 2) := Nat.mul_le_mul_left _ h1
      have h3 : (1 + ATwo n) * (4 * dTwo n * ATwo n ^ 2) ≤ (8 * dTwo n * ATwo n) * ATwo n ^ 2 := by
        have h1A : 1 + ATwo n ≤ 2 * ATwo n := by omega
        calc (1 + ATwo n) * (4 * dTwo n * ATwo n ^ 2)
            ≤ (2 * ATwo n) * (4 * dTwo n * ATwo n ^ 2) := Nat.mul_le_mul_right _ h1A
          _ = (8 * dTwo n * ATwo n) * ATwo n ^ 2 := by ring
      have h4 : ATwo n ^ 2 - 1 ≤ ATwo n ^ 2 := Nat.sub_le _ _
      nlinarith only [h2, h3, h4]
    have hdiv : ((1 + ATwo n) * Nat.sqrt (shellCutoff (ATwo n) (dTwo n)) + (ATwo n ^ 2 - 1)) / ATwo n ^ 2 ≤
        8 * dTwo n * ATwo n + 1 :=
      Nat.div_le_of_le_mul (hnum.trans_eq (mul_comm _ _))
    have h1 : 1 ≤ dTwo n * ATwo n := Nat.mul_pos hd1 hA1
    have h2 : 1 + (8 * dTwo n * ATwo n + 1) ≤ 10 * dTwo n * ATwo n := by nlinarith only [h1]
    omega
  have hV_nat : dTwo n * topRadius (ATwo n) (dTwo n) ^ 2 + 1 ≤ 101 * dTwo n ^ 3 * BTwo n := by
    have hA2B : ATwo n ^ 2 ≤ BTwo n := by unfold BTwo; omega
    have hsq : topRadius (ATwo n) (dTwo n) ^ 2 ≤ 100 * dTwo n ^ 2 * BTwo n := by
      calc topRadius (ATwo n) (dTwo n) ^ 2 ≤ (10 * dTwo n * ATwo n) ^ 2 := Nat.pow_le_pow_left hrad 2
        _ = 100 * dTwo n ^ 2 * ATwo n ^ 2 := by ring
        _ ≤ 100 * dTwo n ^ 2 * BTwo n := Nat.mul_le_mul_left _ hA2B
    have h1 : 1 ≤ dTwo n ^ 3 * BTwo n := Nat.succ_le_of_lt (by unfold BTwo; positivity)
    calc dTwo n * topRadius (ATwo n) (dTwo n) ^ 2 + 1
        ≤ dTwo n * (100 * dTwo n ^ 2 * BTwo n) + dTwo n ^ 3 * BTwo n := Nat.add_le_add (Nat.mul_le_mul_left _ hsq) h1
      _ = 101 * dTwo n ^ 3 * BTwo n := by ring
  have hd_le := dTwo_le_three_sqrt (by omega : 4 ≤ n)
  have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have hnsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hd3 : (101 : ℝ) * (dTwo n : ℝ) ^ 3 ≤ overheadTwo 13 n := by
    have h1 : (dTwo n : ℝ) ^ 3 ≤ (3 * √(n : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hd_le 3
    have h2 : (101 : ℝ) * (3 * √(n : ℝ)) ^ 3 ≤ 101 * 27 * (n : ℝ) ^ 2 := by
      have hsq_le : √(n : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 := by
        have : √(n : ℝ) ≤ (n : ℝ) := by nlinarith only [hnsq, hsq4]
        calc √(n : ℝ) ^ 3 = √(n : ℝ) ^ 2 * √(n : ℝ) := by ring
          _ = (n : ℝ) * √(n : ℝ) := by rw [hnsq]
          _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = (n : ℝ) ^ 2 := by ring
      nlinarith only [hsq_le]
    have h114 : (101 * 27 : ℝ) ≤ 24 * overheadTwo 3 n := by
      have : (114 : ℝ) ≤ (2 : ℝ) ^ (12 : ℝ) := by norm_num
      have h3 : (12 : ℝ) ≤ 3 * √(n : ℝ) := by linarith only [hsq4]
      have hpow : (2 : ℝ) ^ (12 : ℝ) ≤ overheadTwo 3 n :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
      linarith only [this, hpow]
    have hn2 : 24 * (n : ℝ) ^ 2 ≤ overheadTwo 10 n := poly_le_overheadTwo hn le_rfl
    have hmul : (101 * 27 : ℝ) * (n : ℝ) ^ 2 ≤ overheadTwo 3 n * overheadTwo 10 n := by
      have h0 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      have h3 : (101 * 27 : ℝ) * (n : ℝ) ^ 2 ≤ (24 * overheadTwo 3 n) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h114 h0
      have h4 : (24 * overheadTwo 3 n) * (n : ℝ) ^ 2 = overheadTwo 3 n * (24 * (n : ℝ) ^ 2) := by ring
      exact (h3.trans_eq h4).trans (mul_le_mul_of_nonneg_left hn2 (overheadTwo_pos _ _).le)
    rw [overheadTwo_mul] at hmul
    have h13 : (3 : ℝ) + 10 = 13 := by norm_num
    rw [h13] at hmul
    nlinarith only [h1, h2, hmul]
  have hB : (BTwo n : ℝ) ≤ overheadTwo 2 n := by
    refine (BTwo_le_overhead hn1).trans ?_
    unfold overheadTwo; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsq4])
  have hcast : ((dTwo n * topRadius (ATwo n) (dTwo n) ^ 2 + 1 : ℕ) : ℝ) ≤
      101 * (dTwo n : ℝ) ^ 3 * (BTwo n : ℝ) := by exact_mod_cast hV_nat
  calc _ ≤ overheadTwo 13 n * overheadTwo 2 n :=
        hcast.trans (mul_le_mul hd3 hB (by positivity) (overheadTwo_pos _ _).le)
    _ = overheadTwo 15 n := by rw [overheadTwo_mul]; norm_num

/-- **THE KEY `Y^2` FREQUENCY THEOREM (`kiltz_freq_prod_le_overhead_Y2`):**
For Kiltz's Section 2 parameters `(dTwo n, gTwo n, ATwo n)` (`n ≥ 16`), the product of table
frequency sizes over the `gTwo n + 1` tables of `S.kiltzQuadTables M₀` is bounded by
`overheadTwo (C_v + 230) n * (YTwo n : ℝ) ^ 2` (NOT `Y^4`!). -/
theorem kiltz_freq_prod_le_overhead_Y2 {n : ℕ} (hn : 16 ≤ n) (S : KiltzBoxSpec) (M₀ : ℕ)
    {C_v : ℝ} (hd : S.d = dTwo n) (hg : S.g = gTwo n) (hA : S.A = ATwo n)
    (hV : ((S.V_top + 1 : ℕ) : ℝ) ≤ overheadTwo C_v n) :
    (((S.kiltzQuadTables M₀).map fun t => 8 * (S.kiltzQuadTables M₀).length * (t.cutoff + 1)).prod : ℝ) ≤
      overheadTwo (C_v + 230) n * (YTwo n : ℝ) ^ 2 := by
  have hn4 : 4 ≤ n := by omega
  have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have hn_sq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have hd_le := dTwo_le_three_sqrt hn4
  have hg_le := gTwo_le_two_sqrt_clog hn4
  have hg_sq : (gTwo n : ℝ) ≤ 2 * √(n : ℝ) := by
    have hcl : (Nat.clog 2 n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self (n := n)).le
    linarith only [hg_le, Real.sqrt_le_sqrt hcl]
  have hlen : (S.kiltzQuadTables M₀).length = gTwo n + 1 := by rw [S.kiltzQuadTables_length, hg]
  have hsplit : (((S.kiltzQuadTables M₀).map fun t => 8 * (S.kiltzQuadTables M₀).length * (t.cutoff + 1)).prod : ℝ) =
      (((8 * (gTwo n + 1) * (shellCutoff (ATwo n) (dTwo n) + 1) : ℕ) : ℝ) ^ (gTwo n)) *
      ((8 * (gTwo n + 1) * (S.V_top + 1) : ℕ) : ℝ) := by
    rw [hlen]; unfold KiltzBoxSpec.kiltzQuadTables
    simp only [List.map_append, List.map_map, List.map_singleton, List.prod_append, List.prod_singleton,
      Function.comp_def, KiltzBoxSpec.levelTable, KiltzBoxSpec.topBallTable, hd, hg, hA,
      List.map_const', List.length_finRange, List.prod_replicate, Nat.cast_mul, Nat.cast_pow]
  rw [hsplit]
  have hcut : shellCutoff (ATwo n) (dTwo n) + 1 ≤ (2 * dTwo n + 1) * (BTwo n) ^ 2 := by
    unfold shellCutoff
    have hB : ATwo n ^ 2 + 1 = BTwo n := rfl
    have hB1 : 1 ≤ BTwo n ^ 2 := Nat.succ_le_of_lt (by unfold BTwo; positivity)
    have hdiv : dTwo n * (4 * BTwo n) ^ 2 / 12 ≤ 2 * dTwo n * BTwo n ^ 2 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by decide)]
      have e1 : dTwo n * (4 * BTwo n) ^ 2 = 16 * (dTwo n * BTwo n ^ 2) := by ring
      have e2 : 2 * dTwo n * BTwo n ^ 2 * 12 = 24 * (dTwo n * BTwo n ^ 2) := by ring
      omega
    rw [hB]; nlinarith only [hdiv, hB1]
  have hbase : ((8 * (gTwo n + 1) * (2 * dTwo n + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n + 10) := by
    have hn_cl : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by exact_mod_cast Nat.le_pow_clog (by decide) n
    have h1 : (gTwo n : ℝ) + 1 ≤ 3 * √(n : ℝ) := by linarith only [hg_sq, hsq4]
    have h2 : 2 * (dTwo n : ℝ) + 1 ≤ 7 * √(n : ℝ) := by linarith only [hd_le, hsq4]
    have h3 : ((gTwo n : ℝ) + 1) * (2 * (dTwo n : ℝ) + 1) ≤ (3 * √(n : ℝ)) * (7 * √(n : ℝ)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (3 * √(n : ℝ)) * (7 * √(n : ℝ)) = 21 * (n : ℝ) := by linear_combination 21 * hn_sq
    rw [pow_add, show (2 : ℝ) ^ 10 = 1024 by norm_num]
    push_cast; linarith only [h3, h4, hn_cl, Nat.cast_nonneg (α := ℝ) n]
  have hlev_pow : (((8 * (gTwo n + 1) * (shellCutoff (ATwo n) (dTwo n) + 1) : ℕ) : ℝ) ^ gTwo n) ≤
      overheadTwo 220 n * (YTwo n : ℝ) ^ 2 := by
    have h1 : ((8 * (gTwo n + 1) * (shellCutoff (ATwo n) (dTwo n) + 1) : ℕ) : ℝ) ≤
        ((8 * (gTwo n + 1) * (2 * dTwo n + 1) : ℕ) : ℝ) * (BTwo n : ℝ) ^ 2 := by
      have : 8 * (gTwo n + 1) * (shellCutoff (ATwo n) (dTwo n) + 1) ≤
          (8 * (gTwo n + 1) * (2 * dTwo n + 1)) * (BTwo n) ^ 2 := by
        calc _ ≤ 8 * (gTwo n + 1) * ((2 * dTwo n + 1) * BTwo n ^ 2) := Nat.mul_le_mul_left _ hcut
          _ = _ := by ring
      exact_mod_cast this
    have hY2 : ((BTwo n : ℝ) ^ 2) ^ gTwo n = (YTwo n : ℝ) ^ 2 := by
      unfold YTwo; push_cast; rw [← pow_mul, ← pow_mul, mul_comm]
    have hcl4 : (4 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
      have : 4 ≤ Nat.clog 2 n := by simpa using Nat.clog_mono_right 2 (show 2 ^ 4 ≤ n by omega)
      exact_mod_cast this
    have hpow : ((8 * (gTwo n + 1) * (2 * dTwo n + 1) : ℕ) : ℝ) ^ gTwo n ≤ overheadTwo 220 n := by
      calc _ ≤ ((2 : ℝ) ^ (Nat.clog 2 n + 10)) ^ gTwo n := pow_le_pow_left₀ (by positivity) hbase _
        _ = (2 : ℝ) ^ (((Nat.clog 2 n + 10) * gTwo n : ℕ) : ℝ) := by rw [← pow_mul, ← Real.rpow_natCast]
        _ ≤ overheadTwo 220 n := by
            unfold overheadTwo; apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have h10 : (Nat.clog 2 n : ℝ) + 10 ≤ 4 * (Nat.clog 2 n : ℝ) := by linarith only [hcl4]
            have hm := mul_le_mul_of_nonneg_right h10 (Nat.cast_nonneg (α := ℝ) (gTwo n))
            have hgc := gTwo_mul_clog_le_sqrt hn4
            push_cast; linarith only [hm, hgc]
    calc _ ≤ (((8 * (gTwo n + 1) * (2 * dTwo n + 1) : ℕ) : ℝ) * (BTwo n : ℝ) ^ 2) ^ gTwo n :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = ((8 * (gTwo n + 1) * (2 * dTwo n + 1) : ℕ) : ℝ) ^ gTwo n * (YTwo n : ℝ) ^ 2 := by rw [mul_pow, hY2]
      _ ≤ overheadTwo 220 n * (YTwo n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hpow (by positivity)
  have htop_pref : (8 : ℝ) * ((gTwo n : ℝ) + 1) ≤ overheadTwo 10 n := by
    refine poly_le_overheadTwo hn ?_
    have h1 : (8 : ℝ) * ((gTwo n : ℝ) + 1) ≤ 24 * √(n : ℝ) := by linarith only [hg_sq, hsq4]
    have h2 : √(n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : √(n : ℝ) ≤ (n : ℝ) := by nlinarith only [hn_sq, hsq4]
      nlinarith only [this, hsq4, hn_sq]
    linarith only [h1, h2]
  have htop : ((8 * (gTwo n + 1) * (S.V_top + 1) : ℕ) : ℝ) ≤ overheadTwo (C_v + 10) n := by
    calc ((8 * (gTwo n + 1) * (S.V_top + 1) : ℕ) : ℝ)
        = (8 * ((gTwo n : ℝ) + 1)) * ((S.V_top + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ overheadTwo 10 n * overheadTwo C_v n := mul_le_mul htop_pref hV (by positivity) (overheadTwo_pos _ _).le
      _ = overheadTwo (C_v + 10) n := by rw [overheadTwo_mul]; congr 1; ring
  calc _ ≤ (overheadTwo 220 n * (YTwo n : ℝ) ^ 2) * overheadTwo (C_v + 10) n :=
        mul_le_mul hlev_pow htop (by positivity) (by positivity [overheadTwo_pos 220 n])
    _ = (overheadTwo 220 n * overheadTwo (C_v + 10) n) * (YTwo n : ℝ) ^ 2 := by ring
    _ = overheadTwo (C_v + 230) n * (YTwo n : ℝ) ^ 2 := by rw [overheadTwo_mul]; congr 2; ring

end LHalf2.SingleLevelLayout
