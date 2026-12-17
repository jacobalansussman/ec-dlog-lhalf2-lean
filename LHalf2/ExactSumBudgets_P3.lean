import LHalf2.ExactSumBudgets_P2

/-!
# Kiltz Single-Level Window Precision & Scale-Group Bound (`ExactSumBudgets_P3`)

Bounds `windowPrecM`, `jwA0`, each `1 + 2 * jwLevelAt inp iv.len`, and the total dyadic
scale-group product `(jwScaleRadices inp).prod ≤ overheadTwo _ n * n^(dTwo n / 2)`.
-/

namespace LHalf2.ExactSumTM

open Finset BigOperators Real
open ECIdentity.Rate
open Sqrt12.NodeTypes Sqrt12.JointWindows Sqrt12.JointWindowPT
open LHalf2.RateTwo LHalf2.SingleLevelLayout

private lemma YTwo_size_le {n : ℕ} (hn : 16 ≤ n) :
    ((YTwo n).size : ℝ) ≤ scale n + 4 * √(n : ℝ) + 8 := by
  have hn1 : 1 < n := by omega
  have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have hlog1 : (1 : ℝ) ≤ logb 2 (n : ℝ) := log₂_ge_one hn1
  have hcl_le_2l : (Nat.clog 2 n : ℝ) ≤ 2 * logb 2 (n : ℝ) := by
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self (by decide) hn1
    have h1 : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < logb 2 (n : ℝ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast]; exact_mod_cast hlt
    have hcl1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn1
    rw [Nat.cast_sub hcl1, Nat.cast_one] at h1; linarith only [h1, hlog1]
  have hgb := (grouped_bounds_two hn1).2
  have hnd : (n : ℝ) / (dTwo n : ℝ) ≤ scale n := by
    have hd_ge : 2 * √((n : ℝ) / (Nat.clog 2 n : ℝ)) ≤ (dTwo n : ℝ) := Nat.le_ceil _
    have hd_pos : (0 : ℝ) < (dTwo n : ℝ) := by exact_mod_cast tuning_two.dim_pos hn1
    have hcl_pos : (0 : ℝ) < (Nat.clog 2 n : ℝ) := by exact_mod_cast Nat.clog_pos (by decide) hn1
    rw [div_le_iff₀ hd_pos]
    have h2 : √(Nat.clog 2 n : ℝ) ≤ 2 * √(logb 2 (n : ℝ)) := by
      have := Real.sqrt_le_sqrt hcl_le_2l; rw [Real.sqrt_mul (by norm_num)] at this
      have hsq2 : √(2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith only [this, hsq2, Real.sqrt_nonneg (logb 2 (n : ℝ))]
    calc (n : ℝ) = (√(Nat.clog 2 n : ℝ) / 2) * (2 * √((n : ℝ) / (Nat.clog 2 n : ℝ))) * √(n : ℝ) := by
          rw [Real.sqrt_div (by positivity)]; field_simp [hcl_pos.ne']; linarith only [hnsq]
      _ ≤ √(logb 2 (n : ℝ)) * (dTwo n : ℝ) * √(n : ℝ) := by
          have ha := mul_le_mul (show √(Nat.clog 2 n : ℝ) / 2 ≤ √(logb 2 (n : ℝ)) by linarith only [h2])
            hd_ge (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
      _ = scale n * (dTwo n : ℝ) := by unfold scale; rw [Real.sqrt_mul (by positivity)]; ring
  have hY_r : (YTwo n : ℝ) < (2 : ℝ) ^ (Nat.ceil (scale n + 4 * √(n : ℝ) + 7) : ℕ) := by
    have hYp : (0 : ℝ) < (YTwo n : ℝ) := by exact_mod_cast YTwo_pos n
    rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hYp, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (lt_of_le_of_lt (show logb 2 (YTwo n : ℝ) ≤ scale n + 4 * √(n : ℝ) + 6 by linarith only [hgb, hnd])
        (lt_of_lt_of_le (by linarith only []) (Nat.le_ceil _)))
  have hsz_nat : (YTwo n).size ≤ Nat.ceil (scale n + 4 * √(n : ℝ) + 7) := Nat.size_le.mpr (by exact_mod_cast hY_r)
  have h1 : ((YTwo n).size : ℝ) ≤ (Nat.ceil (scale n + 4 * √(n : ℝ) + 7) : ℝ) := by exact_mod_cast hsz_nat
  have hsc0 : (0 : ℝ) ≤ scale n := Real.sqrt_nonneg _
  have h2 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ scale n + 4 * √(n : ℝ) + 7 by
    linarith only [hsc0, Real.sqrt_nonneg (n : ℝ)])
  linarith only [h1, h2]

private lemma kiltzBox_windowPrecM_le {n : ℕ} (hn : 16 ≤ n) {C_in : ℝ} (hC : 1 ≤ C_in)
    (inp : NodeInput) {maxCut : ℕ}
    (hmaxC : (maxCut : ℝ) ≤ overheadTwo (C_in + 15) n)
    (hmb : (inp.massBits : ℝ) ≤ 16 * (C_in + 20) * (n : ℝ))
    (hpsl : (inp.primeSearchLimit : ℝ) ≤ overheadTwo (4 * C_in + 60) n)
    (h_qt_len : inp.quadTables.length = gTwo n + 1)
    (h_qt_cut : ∀ t ∈ inp.quadTables, t.cutoff + 1 ≤ maxCut) :
    (inp.windowPrecM : ℝ) ≤ 1000 * (C_in + 20) * (n : ℝ) ^ 2 := by
  have hn4 : 4 ≤ n := by omega
  have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have h2ov : (2 : ℝ) ≤ overheadTwo 1 n := two_le_overheadTwo le_rfl (by omega)
  have hpsl_sz : ((inp.primeSearchLimit + 1).size : ℝ) ≤ (4 * C_in + 61 + 1) * √(n : ℝ) := by
    apply nat_size_le_of_overheadTwo (by omega) (by linarith only [hC])
    have h1o : (1 : ℝ) ≤ overheadTwo (4 * C_in + 60) n := one_le_overheadTwo (by linarith only [hC])
    push_cast
    calc (inp.primeSearchLimit : ℝ) + 1 ≤ 2 * overheadTwo (4 * C_in + 60) n := by linarith only [hpsl, h1o]
      _ ≤ overheadTwo 1 n * overheadTwo (4 * C_in + 60) n := mul_le_mul_of_nonneg_right h2ov (overheadTwo_pos _ _).le
      _ = overheadTwo (4 * C_in + 61) n := by rw [overheadTwo_mul]; congr 1; ring
  have hg_sq : (gTwo n : ℝ) ≤ 2 * √(n : ℝ) := by
    have hcl : (Nat.clog 2 n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self (n := n)).le
    linarith only [gTwo_le_two_sqrt_clog hn4, Real.sqrt_le_sqrt hcl]
  have hqt_sq : (inp.quadTables.length : ℝ) ≤ 3 * √(n : ℝ) := by
    rw [h_qt_len]; push_cast; linarith only [hg_sq, hsq4]
  have hp0 : (inp.outerP0 : ℝ) ≤ (8 * C_in + 126) * √(n : ℝ) := by
    unfold NodeInput.outerP0; push_cast; linarith only [hpsl_sz, hsq4]
  have hpf : (inp.outerPf : ℝ) ≤ 40 * (C_in + 20) * (n : ℝ) := by
    unfold NodeInput.outerPf; push_cast
    have hm := mul_le_mul hqt_sq hpsl_sz (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    have heq : 3 * √(n : ℝ) * ((4 * C_in + 61 + 1) * √(n : ℝ)) = 3 * (4 * C_in + 62) * (n : ℝ) := by
      linear_combination 3 * (4 * C_in + 62) * hnsq
    have hsq_n : √(n : ℝ) ≤ (n : ℝ) / 4 := by nlinarith only [hnsq, hsq4]
    have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hp0, hmb, hm, heq, hsq_n, hn16, hC]
  have hlogNf : (inp.outerLogNf : ℝ) ≤ 3 * (C_in + 26) * (n : ℝ) := by
    unfold NodeInput.outerLogNf
    have hterm : ∀ t ∈ inp.quadTables, ((8 * inp.quadTables.length * (t.cutoff + 1)).size : ℝ) ≤ (C_in + 25 + 1) * √(n : ℝ) := fun t ht => by
      apply nat_size_le_of_overheadTwo (by omega) (by linarith only [hC])
      have hcut : ((t.cutoff + 1 : ℕ) : ℝ) ≤ overheadTwo (C_in + 15) n :=
        (by exact_mod_cast h_qt_cut t ht : ((t.cutoff + 1 : ℕ) : ℝ) ≤ (maxCut : ℝ)).trans hmaxC
      have h8h : ((8 * inp.quadTables.length : ℕ) : ℝ) ≤ overheadTwo 10 n := by
        refine poly_le_overheadTwo hn ?_
        have h1 : √(n : ℝ) ≤ (n : ℝ) := by nlinarith only [hnsq, hsq4]
        have hsq_le : √(n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [h1, hsq4]
        push_cast; linarith only [hqt_sq, hsq_le]
      push_cast at h8h hcut ⊢
      calc 8 * (inp.quadTables.length : ℝ) * ((t.cutoff : ℝ) + 1)
          ≤ overheadTwo 10 n * overheadTwo (C_in + 15) n :=
            mul_le_mul h8h hcut (by positivity) (overheadTwo_pos _ _).le
        _ = overheadTwo (C_in + 25) n := by rw [overheadTwo_mul]; congr 1; ring
    have hgen : ∀ l : List QuadTableData, (∀ t ∈ l, t ∈ inp.quadTables) →
        ((l.map fun t => (8 * inp.quadTables.length * (t.cutoff + 1)).size).sum : ℝ) ≤
        (l.length : ℝ) * ((C_in + 26) * √(n : ℝ)) := by
      intro l hl; induction l with
      | nil => simp
      | cons t rs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := hterm t (hl t List.mem_cons_self)
        have h2 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        rw [add_mul, one_mul]; linarith only [h1, h2]
    have hsum := hgen inp.quadTables fun _ h => h
    have hnn_c : (0 : ℝ) ≤ (C_in + 26) * √(n : ℝ) := mul_nonneg (by linarith only [hC]) (Real.sqrt_nonneg _)
    have hm := mul_le_mul_of_nonneg_right hqt_sq hnn_c
    have heq : 3 * √(n : ℝ) * ((C_in + 26) * √(n : ℝ)) = 3 * (C_in + 26) * (n : ℝ) := by
      linear_combination 3 * (C_in + 26) * hnsq
    linarith only [hsum, hm, heq]
  have hlogWf : (inp.outerLogWf : ℝ) ≤ 900 * (C_in + 20) * (n : ℝ) ^ 2 := by
    unfold NodeInput.outerLogWf
    have hterm : ∀ t ∈ inp.quadTables,
        (((t.cutoff + 1).size + 5 * inp.outerPf + (inp.primeSearchLimit + 1).size : ℕ) : ℝ) ≤
          220 * (C_in + 20) * (n : ℝ) := fun t ht => by
      have hcsz : ((t.cutoff + 1).size : ℝ) ≤ (C_in + 15 + 1) * √(n : ℝ) :=
        nat_size_le_of_overheadTwo (by omega) (by linarith only [hC])
          ((by exact_mod_cast h_qt_cut t ht : ((t.cutoff + 1 : ℕ) : ℝ) ≤ (maxCut : ℝ)).trans hmaxC)
      have hsq_n : √(n : ℝ) ≤ (n : ℝ) / 4 := by nlinarith only [hnsq, hsq4]
      push_cast; nlinarith only [hcsz, hpf, hpsl_sz, hsq_n, hC]
    have hgen : ∀ l : List QuadTableData, (∀ t ∈ l, t ∈ inp.quadTables) →
        ((l.map fun t => (t.cutoff + 1).size + 5 * inp.outerPf + (inp.primeSearchLimit + 1).size).sum : ℝ) ≤
        (l.length : ℝ) * (220 * (C_in + 20) * (n : ℝ)) := by
      intro l hl; induction l with
      | nil => simp
      | cons t rs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := hterm t (hl t List.mem_cons_self)
        simp only [Nat.cast_add] at h1
        have h2 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        rw [add_mul, one_mul]; linarith only [h1, h2]
    have hsum := hgen inp.quadTables fun _ h => h
    have hqt_n : (inp.quadTables.length : ℝ) ≤ (n : ℝ) := by
      have : √(n : ℝ) ≤ (n : ℝ) / 4 := by nlinarith only [hnsq, hsq4]
      linarith only [hqt_sq, this]
    have hnn_n : (0 : ℝ) ≤ 220 * (C_in + 20) * (n : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hC])) (Nat.cast_nonneg _)
    have hm := mul_le_mul_of_nonneg_right hqt_n hnn_n
    have heq : (n : ℝ) * (220 * (C_in + 20) * (n : ℝ)) = 220 * (C_in + 20) * (n : ℝ) ^ 2 := by ring
    linarith only [hsum, hm, heq, hC, sq_nonneg (n : ℝ)]
  unfold NodeInput.windowPrecM; push_cast
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq_n : √(n : ℝ) ≤ (n : ℝ) := by nlinarith only [hnsq, hsq4]
  have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 / 16 := by nlinarith only [hn16]
  nlinarith only [hp0, hlogNf, hmb, hlogWf, hsq_n, hn_sq, hn16, hC]

theorem kiltzBox_window_and_scale {n : ℕ} (hn : 16 ≤ n) {C_in : ℝ} {S : KiltzBoxSpec} {p e m : ℕ}
    {fRem : List ℕ} {bases : List BaseTermData} {totalExpBound : ℕ}
    (B : KiltzBoxInputBudget n C_in S p e m fRem bases totalExpBound) :
    let inp := buildKiltzNodeInput S p e m fRem bases totalExpBound
    let K_c := budgetLogConst C_in
    (inp.windowPrecM : ℝ) ≤ 1000 * (C_in + 20) * (n : ℝ) ^ 2 ∧
    (∀ iv ∈ inp.affIntervals, ((1 + 2 * jwLevelAt inp iv.len : ℕ) : ℝ) ≤ (4 * (K_c : ℝ) + 60) * scale n) ∧
    ((jwScaleRadices inp).prod : ℝ) ≤
      overheadTwo (4 * logb 2 (4 * (K_c : ℝ) + 60) + 16) n * (n : ℝ) ^ ((dTwo n : ℝ) / 2) := by
  intro inp0 K_c
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  obtain ⟨_, hmaxC, _, hmb, hpsl⟩ := kiltzBox_valid_and_psl hn B
  change (inp0.massBits : ℝ) ≤ 16 * (C_in + 20) * (n : ℝ) at hmb
  change (inp0.primeSearchLimit : ℝ) ≤ overheadTwo (4 * C_in + 60) n at hpsl
  have h_qt_len : inp0.quadTables.length = gTwo n + 1 := by
    change (S.kiltzQuadTables (p ^ e)).length = gTwo n + 1; rw [S.kiltzQuadTables_length, B.hg]
  have h_qt_cut : ∀ t ∈ inp0.quadTables, t.cutoff + 1 ≤ S.maxCutoffPlusOne := fun t ht => by
    change t ∈ S.kiltzQuadTables (p ^ e) at ht
    simp only [KiltzBoxSpec.kiltzQuadTables, List.mem_append, List.mem_map, List.mem_finRange,
      true_and, List.mem_singleton] at ht
    rcases ht with ⟨ν, rfl⟩ | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h_aff_len : inp0.affIntervals.length = dTwo n := by
    change S.kiltzAffIntervals.length = dTwo n; simp [KiltzBoxSpec.kiltzAffIntervals, B.hd]
  have h_aff_iv : ∀ iv ∈ inp0.affIntervals, iv.len ≤ YTwo n := fun iv hiv => by
    change iv ∈ S.kiltzAffIntervals at hiv
    simp only [KiltzBoxSpec.kiltzAffIntervals, List.mem_ofFn] at hiv
    obtain ⟨i, rfl⟩ := hiv; exact B.hlen_le i
  generalize heq : inp0 = inp at hmb hpsl h_qt_len h_qt_cut h_aff_len h_aff_iv ⊢
  clear heq inp0
  have hwinM : (inp.windowPrecM : ℝ) ≤ 1000 * (C_in + 20) * (n : ℝ) ^ 2 :=
    kiltzBox_windowPrecM_le hn B.hC inp hmaxC hmb hpsl h_qt_len h_qt_cut
  have hKc_bd : C_in + 20 ≤ (2 : ℝ) ^ (K_c - 10) := by
    have h1 : (⌈C_in⌉₊ + 20 : ℕ) ≤ 2 ^ Nat.clog 2 (⌈C_in⌉₊ + 20) := Nat.le_pow_clog (by decide) _
    have h2 : C_in + 20 ≤ ((⌈C_in⌉₊ + 20 : ℕ) : ℝ) := by push_cast; linarith only [Nat.le_ceil C_in]
    have h3 : ((2 ^ Nat.clog 2 (⌈C_in⌉₊ + 20) : ℕ) : ℝ) = (2 : ℝ) ^ (K_c - 10) := by
      dsimp only [K_c, budgetLogConst]; simp
    exact h2.trans ((by exact_mod_cast h1 : _ ≤ ((2 ^ Nat.clog 2 (⌈C_in⌉₊ + 20) : ℕ) : ℝ)).trans_eq h3)
  have hA0_le : jwA0 inp < 2 ^ (K_c + 2 * Nat.clog 2 n + 5) := by
    rw [jwA0_eq_cutoff]
    have hcut := cutoff_le_linear (jwT inp)
    have hT_r : (4 * (jwT inp + 1) : ℝ) < (2 : ℝ) ^ (K_c + 2 * Nat.clog 2 n + 5) := by
      have hd3 := dTwo_le_three_sqrt hn4
      have hsq_n0 : √(n : ℝ) ≤ (n : ℝ) := by nlinarith only [hnsq, hsq4]
      have hsq_n : √(n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hsq_n0, hsq4]
      have hn_cl : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by exact_mod_cast Nat.le_pow_clog (by decide) n
      have hT : (jwT inp + 1 : ℝ) ≤ 1050 * (C_in + 20) * (n : ℝ) ^ 2 := by
        unfold jwT; rw [h_aff_len]; push_cast
        have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn16]
        nlinarith only [hwinM, hmb, hd3, hsq_n, hn_sq, hn16, B.hC]
      have h4200 : (4200 : ℝ) < (2 : ℝ) ^ 15 := by norm_num
      have h2K : (2 : ℝ) ^ (K_c + 2 * Nat.clog 2 n + 5) = (2 : ℝ) ^ 15 * (2 : ℝ) ^ (K_c - 10) * ((2 : ℝ) ^ Nat.clog 2 n) ^ 2 := by
        have hK10 : 10 ≤ K_c := by dsimp only [K_c, budgetLogConst]; omega
        rw [← pow_mul, mul_comm (Nat.clog 2 n) 2, ← pow_add, ← pow_add]; congr 1; omega
      rw [h2K]
      have hn2_le : (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ Nat.clog 2 n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_cl 2
      have hpos_n2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (by exact_mod_cast (by omega : 0 < n)) 2
      have hpos_K : (0 : ℝ) < (2 : ℝ) ^ (K_c - 10) := pow_pos (by norm_num) _
      have ha : 4200 * (C_in + 20) < (2 : ℝ) ^ 15 * (2 : ℝ) ^ (K_c - 10) := by
        nlinarith only [h4200, hKc_bd, B.hC, hpos_K]
      have hb : 4200 * (C_in + 20) * (n : ℝ) ^ 2 < (2 : ℝ) ^ 15 * (2 : ℝ) ^ (K_c - 10) * ((2 : ℝ) ^ Nat.clog 2 n) ^ 2 := by
        nlinarith only [ha, hn2_le, hpos_n2, hpos_K]
      linarith only [hT, hb]
    have hnat : 4 * (jwT inp + 1) < 2 ^ (K_c + 2 * Nat.clog 2 n + 5) := by exact_mod_cast hT_r
    omega
  have hlog1 : (1 : ℝ) ≤ logb 2 (n : ℝ) := log₂_ge_one hn1
  have hcl_le_2l : (Nat.clog 2 n : ℝ) ≤ 2 * logb 2 (n : ℝ) := by
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self (by decide) hn1
    have h1 : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < logb 2 (n : ℝ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast]; exact_mod_cast hlt
    have hcl1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn1
    rw [Nat.cast_sub hcl1, Nat.cast_one] at h1; linarith only [h1, hlog1]
  have hscale_ge : (8 : ℝ) ≤ scale n := by
    have hlog4 : (4 : ℝ) ≤ logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
    have hsq_l : (2 : ℝ) ≤ √(logb 2 (n : ℝ)) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith only [hlog4]
    unfold scale; rw [Real.sqrt_mul (by positivity)]; nlinarith only [hsq4, hsq_l]
  have hsq_le_scale : √(n : ℝ) ≤ scale n := by
    unfold scale; rw [Real.sqrt_mul (by positivity)]
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr hlog1)
  have hcl_le_2scale : (Nat.clog 2 n : ℝ) ≤ 2 * scale n := by
    have hsq_l : √(logb 2 (n : ℝ)) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (log₂_le_self n)
    have hl_le_sc : logb 2 (n : ℝ) ≤ scale n := by
      unfold scale; rw [Real.sqrt_mul (by positivity)]
      calc logb 2 (n : ℝ) = √(logb 2 (n : ℝ)) * √(logb 2 (n : ℝ)) := (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ √(n : ℝ) * √(logb 2 (n : ℝ)) := mul_le_mul_of_nonneg_right hsq_l (Real.sqrt_nonneg _)
    linarith only [hcl_le_2l, hl_le_sc]
  have hY_sz := YTwo_size_le hn
  have hiv_fac : ∀ iv ∈ inp.affIntervals, ((1 + 2 * jwLevelAt inp iv.len : ℕ) : ℝ) ≤ (4 * (K_c : ℝ) + 60) * scale n := by
    intro iv hiv
    have hlv : jwLevelAt inp iv.len ≤ (K_c + 2 * Nat.clog 2 n + 6) + (YTwo n).size := by
      unfold jwLevelAt
      apply Nat.size_le.mpr
      calc 2 * jwA0 inp * iv.len ≤ 2 * jwA0 inp * YTwo n := Nat.mul_le_mul_left _ (h_aff_iv iv hiv)
        _ < 2 ^ (K_c + 2 * Nat.clog 2 n + 6) * 2 ^ (YTwo n).size := by
            have h1 : 2 * jwA0 inp < 2 ^ (K_c + 2 * Nat.clog 2 n + 6) := by rw [pow_succ']; omega
            exact Nat.mul_lt_mul'' h1 (Nat.lt_size_self _)
        _ = 2 ^ ((K_c + 2 * Nat.clog 2 n + 6) + (YTwo n).size) := (pow_add 2 _ _).symm
    have hlv_r : (jwLevelAt inp iv.len : ℝ) ≤ (K_c : ℝ) + 2 * (Nat.clog 2 n : ℝ) + 6 + ((YTwo n).size : ℝ) := by
      exact_mod_cast hlv
    push_cast
    have hKc_sc : (K_c : ℝ) ≤ (K_c : ℝ) * scale n :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hscale_ge])
    linarith only [hlv_r, hY_sz, hcl_le_2scale, hsq_le_scale, hscale_ge, hKc_sc]
  have hjwScale : ((jwScaleRadices inp).prod : ℝ) ≤
      overheadTwo (4 * logb 2 (4 * (K_c : ℝ) + 60) + 16) n * (n : ℝ) ^ ((dTwo n : ℝ) / 2) := by
    have hprod_le : ((jwScaleRadices inp).prod : ℝ) ≤ ((4 * (K_c : ℝ) + 60) * scale n) ^ dTwo n := by
      rw [← h_aff_len]
      have hgen : ∀ l : List AffIntervalData, (∀ iv ∈ l, iv ∈ inp.affIntervals) →
          ((l.map fun iv => 1 + 2 * jwLevelAt inp iv.len).prod : ℝ) ≤ ((4 * (K_c : ℝ) + 60) * scale n) ^ l.length := by
        intro l hl; induction l with
        | nil => simp
        | cons iv rs ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_mul, pow_succ']
          have hnn : (0 : ℝ) ≤ (4 * (K_c : ℝ) + 60) * scale n :=
            mul_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) K_c]) (Real.sqrt_nonneg _)
          exact mul_le_mul (hiv_fac iv (hl iv List.mem_cons_self))
            (ih fun x hx => hl x (List.mem_cons_of_mem _ hx)) (Nat.cast_nonneg _) hnn
      simpa only [jwScaleRadices, Nat.cast_list_prod] using hgen inp.affIntervals fun _ h => h
    exact hprod_le.trans (kiltz_scale_pow_dim_le (by linarith only [Nat.cast_nonneg (α := ℝ) K_c]) hn4)
  exact ⟨hwinM, hiv_fac, hjwScale⟩

end LHalf2.ExactSumTM
