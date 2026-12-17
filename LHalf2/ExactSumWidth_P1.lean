import LHalf2.ExactSumBudgets

/-!
# Encoding Width Bound for Kiltz Quadratic Tables (`ExactSumWidth_P1`)

Helper module for `ExactSumWidth`: proves `width_encode_int_le`, `width_encode_bool_list_le`,
and `width_encode_quadTables_le`.
-/

namespace LHalf2.ExactSumTM

open Finset BigOperators Real
open ECSolve.TraceCRT.BinaryPT
open ECIdentity.Rate
open Sqrt12.PTKit Sqrt12.NodeTypes Sqrt12.QuadFormBuild Sqrt12.ModularShell Sqrt12.ShellWeightPT
open LHalf2.RateTwo LHalf2.SingleLevelLayout

lemma width_encode_int_le (z : ℤ) : (encode z).width ≤ z.natAbs.size + 5 := by
  have h1 : |z| ≤ (2 : ℤ) ^ z.natAbs.size := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast (Nat.lt_size_self z.natAbs).le
  exact ECSolve.Integral.width_int_of_bound h1

lemma width_encode_bool_list_le (l : List Bool) : (encode l).width ≤ 4 * l.length + 1 := by
  induction l with
  | nil =>
    have h0 : (encode ([] : List Bool)).width = 1 := by decide
    rw [h0]; simp
  | cons b rs ih =>
    have hw : (encode (b :: rs)).width = (encode b).width + (encode rs).width + 1 := rfl
    have hb : (encode b).width ≤ 2 := by cases b <;> decide
    simp only [List.length_cons]; omega

lemma getD_int_natAbs_le {l : List ℤ} {M : ℕ} (h : ∀ x ∈ l, x.natAbs ≤ M) (k : ℕ) :
    (l.getD k 0).natAbs ≤ M := by
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem _ _ hk]; exact h _ (List.getElem_mem hk)
  · rw [List.getD_eq_default l 0 (by omega)]; simp

private lemma width_encode_quadForm_le (dim B_sz : ℕ) (q : QuadFormData)
    (hl : q.lin.length ≤ dim) (hd_l : q.diagC2.length ≤ dim) (hc_l : q.cross.length ≤ dim)
    (hcr_l : ∀ r ∈ q.cross, r.length ≤ dim)
    (hcb : q.const.natAbs.size ≤ B_sz) (hlb : ∀ x ∈ q.lin, x.natAbs.size ≤ B_sz)
    (hdb : ∀ x ∈ q.diagC2, x.natAbs.size ≤ B_sz)
    (hcrb : ∀ r ∈ q.cross, ∀ x ∈ r, x.natAbs.size ≤ B_sz) :
    (encode q).width ≤ (dim + 2) ^ 2 * (B_sz + 8) + 20 := by
  have hw_c : (encode q.const).width ≤ B_sz + 5 := (width_encode_int_le q.const).trans (by omega)
  have hw_l : (encode q.lin).width ≤ dim * (B_sz + 6) + 1 :=
    (width_encode_list_le q.lin (w := B_sz + 5) (fun x hx => (width_encode_int_le x).trans (by have := hlb x hx; omega))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (B_sz + 6) hl) 1)
  have hw_d : (encode q.diagC2).width ≤ dim * (B_sz + 6) + 1 :=
    (width_encode_list_le q.diagC2 (w := B_sz + 5) (fun x hx => (width_encode_int_le x).trans (by have := hdb x hx; omega))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (B_sz + 6) hd_l) 1)
  have hw_cr : (encode q.cross).width ≤ dim * (dim * (B_sz + 6) + 2) + 1 := by
    refine (width_encode_list_le q.cross (w := dim * (B_sz + 6) + 1) (fun r hr => ?_)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (dim * (B_sz + 6) + 2) hc_l) 1)
    exact (width_encode_list_le r (w := B_sz + 5) (fun x hx => (width_encode_int_le x).trans (by have := hcrb r hr x hx; omega))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (B_sz + 6) (hcr_l r hr)) 1)
  have hq_enc : (encode q).width = ((encode q.const).width + (encode q.lin).width + 1) +
      ((encode q.diagC2).width + (encode q.cross).width + 1) + 1 := rfl
  rw [hq_enc]
  have hexp : (dim + 2) ^ 2 * (B_sz + 8) =
      dim * (dim * (B_sz + 6) + 2) + 2 * (dim * (B_sz + 6)) + (B_sz + 5) +
      2 * dim ^ 2 + 2 * dim * (B_sz + 9) + 3 * B_sz + 27 := by ring
  omega

private structure QuadBounded (dim M : ℕ) (q : QuadFormData) : Prop where
  hl : q.lin.length ≤ dim
  hd : q.diagC2.length ≤ dim
  hc : q.cross.length ≤ dim
  hcr : ∀ r ∈ q.cross, r.length ≤ dim
  hcb : q.const.natAbs ≤ M
  hlb : ∀ x ∈ q.lin, x.natAbs ≤ M
  hdb : ∀ x ∈ q.diagC2, x.natAbs ≤ M
  hcrb : ∀ r ∈ q.cross, ∀ x ∈ r, x.natAbs ≤ M

private lemma quadBounded_affSqVar (dim idx : ℕ) :
    QuadBounded dim 2 (affSqToQuad dim (affVar dim idx)) := by
  have hget : ∀ k : ℕ, ((affVar dim idx).coeffs.getD k 0).natAbs ≤ 1 := fun k =>
    getD_int_natAbs_le (fun x hx => by simp only [affVar, List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; split_ifs <;> decide) k
  refine ⟨by simp [affSqToQuad, affMulToQuad], by simp [affSqToQuad, affMulToQuad],
    by simp [affSqToQuad, affMulToQuad], ?_, by simp [affSqToQuad, affMulToQuad, affVar], ?_, ?_, ?_⟩
  · intro r hr; simp only [affSqToQuad, affMulToQuad, List.mem_ofFn] at hr; obtain ⟨i, rfl⟩ := hr; simp
  · intro x hx; simp only [affSqToQuad, affMulToQuad, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
    have hc0 : (affVar dim idx).const = 0 := rfl
    have hi := hget i.val
    rw [hc0]; simp only [zero_mul, zero_add, Int.natAbs_mul]
    have hmul := Nat.mul_le_mul hi hi; omega
  · intro x hx; simp only [affSqToQuad, affMulToQuad, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
    have hi := hget i.val
    simp only [Int.natAbs_mul]; change 2 * _ * _ ≤ 2
    have hmul := Nat.mul_le_mul hi hi; rw [mul_assoc]; omega
  · intro r hr x hx; simp only [affSqToQuad, affMulToQuad, List.mem_ofFn] at hr
    obtain ⟨i, rfl⟩ := hr; simp only [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx
    split_ifs
    · have hi := hget i.val; have hj := hget j.val
      have ha := Int.natAbs_add_le
        ((affVar dim idx).coeffs.getD i.val 0 * (affVar dim idx).coeffs.getD j.val 0)
        ((affVar dim idx).coeffs.getD j.val 0 * (affVar dim idx).coeffs.getD i.val 0)
      simp only [Int.natAbs_mul] at ha
      have h1 := Nat.mul_le_mul hi hj; have h2 := Nat.mul_le_mul hj hi; omega
    · simp

private lemma quadBounded_add {dim M₁ M₂ : ℕ} {p q : QuadFormData}
    (hp : QuadBounded dim M₁ p) (hq : QuadBounded dim M₂ q) :
    QuadBounded dim (M₁ + M₂) (quadAdd dim p q) := by
  refine ⟨by simp [quadAdd], by simp [quadAdd], by simp [quadAdd], ?_,
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add hp.hcb hq.hcb), ?_, ?_, ?_⟩
  · intro r hr; simp only [quadAdd, List.mem_ofFn] at hr; obtain ⟨i, rfl⟩ := hr; simp
  · intro x hx; simp only [quadAdd, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (getD_int_natAbs_le hp.hlb _) (getD_int_natAbs_le hq.hlb _))
  · intro x hx; simp only [quadAdd, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (getD_int_natAbs_le hp.hdb _) (getD_int_natAbs_le hq.hdb _))
  · intro r hr x hx; simp only [quadAdd, List.mem_ofFn] at hr; obtain ⟨i, rfl⟩ := hr
    simp only [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx
    have h1 : ((p.cross.getD i.val []).getD j.val 0).natAbs ≤ M₁ := by
      by_cases hi : i.val < p.cross.length
      · rw [List.getD_eq_getElem _ _ hi]; exact getD_int_natAbs_le (hp.hcrb _ (List.getElem_mem hi)) _
      · rw [List.getD_eq_default p.cross [] (by omega)]; simp
    have h2 : ((q.cross.getD i.val []).getD j.val 0).natAbs ≤ M₂ := by
      by_cases hi : i.val < q.cross.length
      · rw [List.getD_eq_getElem _ _ hi]; exact getD_int_natAbs_le (hq.hcrb _ (List.getElem_mem hi)) _
      · rw [List.getD_eq_default q.cross [] (by omega)]; simp
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 h2)

private lemma quadBounded_sum {dim M : ℕ} (qs : List QuadFormData)
    (hqs : ∀ q ∈ qs, QuadBounded dim M q) : QuadBounded dim (qs.length * M) (quadSum dim qs) := by
  have hfold : ∀ (l : List QuadFormData) (acc : QuadFormData) (K : ℕ),
      QuadBounded dim K acc → (∀ q ∈ l, QuadBounded dim M q) →
      QuadBounded dim (K + l.length * M) (l.foldl (quadAdd dim) acc) := by
    intro l; induction l with
    | nil => intro acc K ha _; simpa using ha
    | cons q rs ih =>
      intro acc K ha hmem
      have h1 := ih (quadAdd dim acc q) (K + M) (quadBounded_add ha (hmem q List.mem_cons_self))
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      have hK : K + M + rs.length * M = K + (rs.length + 1) * M := by ring
      simpa only [List.foldl_cons, List.length_cons, hK] using h1
  have hz : QuadBounded dim 0 (quadZero dim) := by
    refine ⟨by simp [quadZero], by simp [quadZero], by simp [quadZero], ?_, by simp [quadZero], ?_, ?_, ?_⟩
    · intro r hr; simp only [quadZero, List.mem_replicate] at hr; rw [hr.2]; simp
    · intro x hx; simp only [quadZero, List.mem_replicate] at hx; simp [hx.2]
    · intro x hx; simp only [quadZero, List.mem_replicate] at hx; simp [hx.2]
    · intro r hr x hx; simp only [quadZero, List.mem_replicate] at hr
      rw [hr.2] at hx; simp only [List.mem_replicate] at hx; simp [hx.2]
  simpa only [quadSum, Nat.zero_add] using hfold qs (quadZero dim) 0 hz hqs

theorem width_encode_quadTables_le {n : ℕ} (hn : 16 ≤ n) {C_in : ℝ} {S : KiltzBoxSpec}
    {p e m : ℕ} {fRem : List ℕ} {bases : List BaseTermData} {totalExpBound : ℕ}
    (B : KiltzBoxInputBudget n C_in S p e m fRem bases totalExpBound) :
    ((encode (S.kiltzQuadTables (p ^ e))).width : ℝ) ≤ overheadTwo (2 * C_in + 50) n := by
  have hn4 : 4 ≤ n := by omega
  have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have hdim_le : (S.dim : ℝ) ≤ 15 * √(n : ℝ) := dim_kiltz_le_sqrt hn4 S B.hd B.hg
  obtain ⟨_, hmaxC, _, _, _⟩ := kiltzBox_valid_and_psl hn B
  have hM1 : 1 ≤ p ^ e := Nat.one_le_pow _ _ B.hp.pos
  have hqf_w : ∀ q : QuadFormData, QuadBounded S.dim (4 * S.d) q →
      ((encode q).width : ℝ) ≤ overheadTwo 20 n := fun q hq => by
    have hw := width_encode_quadForm_le S.dim (4 * S.d).size q hq.hl hq.hd hq.hc hq.hcr
      (Nat.size_le_size hq.hcb) (fun x hx => Nat.size_le_size (hq.hlb x hx))
      (fun x hx => Nat.size_le_size (hq.hdb x hx)) (fun r hr x hx => Nat.size_le_size (hq.hcrb r hr x hx))
    have hsz : (4 * S.d).size ≤ 4 * S.d := Nat.size_le.mpr Nat.lt_two_pow_self
    have hd3 : (S.d : ℝ) ≤ 3 * √(n : ℝ) := by rw [B.hd]; exact dTwo_le_three_sqrt hn4
    have hsq_n : √(n : ℝ) ≤ (n : ℝ) / 4 := by nlinarith only [hnsq, hsq4]
    have hw_r : ((encode q).width : ℝ) ≤ ((S.dim : ℝ) + 2) ^ 2 * ((4 * S.d : ℝ) + 8) + 20 := by
      exact_mod_cast hw.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
    have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdim_b : (S.dim : ℝ) + 2 ≤ 16 * √(n : ℝ) := by linarith only [hdim_le, hsq4]
    have h4d_b : 4 * (S.d : ℝ) + 8 ≤ 14 * √(n : ℝ) := by linarith only [hd3, hsq4]
    have hsq_c : (16 * √(n : ℝ)) ^ 2 * (14 * √(n : ℝ)) ≤ 900 * (n : ℝ) ^ 2 := by
      have : (16 * √(n : ℝ)) ^ 2 = 256 * (n : ℝ) := by linear_combination 256 * hnsq
      rw [this]; nlinarith only [hsq_n, hn16]
    have hprod := mul_le_mul (pow_le_pow_left₀ (by positivity) hdim_b 2) h4d_b (by positivity) (by positivity)
    have h24n : 24 * (n : ℝ) ^ 2 ≤ overheadTwo 10 n := poly_le_overheadTwo hn le_rfl
    have h40 : (40 : ℝ) ≤ overheadTwo 10 n := by
      have : (40 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
      exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsq4]))
    calc ((encode q).width : ℝ) ≤ 40 * (24 * (n : ℝ) ^ 2) := by nlinarith only [hw_r, hprod, hsq_c, hn16]
      _ ≤ overheadTwo 10 n * overheadTwo 10 n := mul_le_mul h40 h24n (by positivity) (overheadTwo_pos _ _).le
      _ = overheadTwo 20 n := by rw [overheadTwo_mul]; norm_num
  have htab_w : ∀ t ∈ S.kiltzQuadTables (p ^ e),
      ((encode t).width : ℝ) ≤ overheadTwo (2 * C_in + 40) n := fun t ht => by
    have henc : (encode t).width = (encode t.qForm).width + ((encode t.cutoff).width + (encode t.weights).width + 1) + 1 := rfl
    have hqf : ((encode t.qForm).width : ℝ) ≤ overheadTwo 20 n := by
      simp only [KiltzBoxSpec.kiltzQuadTables, List.mem_append, List.mem_map, List.mem_finRange,
        true_and, List.mem_singleton] at ht
      rcases ht with ⟨ν, rfl⟩ | rfl
      · refine hqf_w _ ?_
        have hsum := quadBounded_sum ((List.finRange S.d).map fun i =>
          quadAdd S.dim (affSqToQuad S.dim (affVar S.dim (S.vVar ν i).val))
            (affSqToQuad S.dim (affVar S.dim (S.wVar ν i).val))) (M := 4) fun q hq => by
          rw [List.mem_map] at hq; obtain ⟨i, _, rfl⟩ := hq
          exact quadBounded_add (quadBounded_affSqVar _ _) (quadBounded_affSqVar _ _)
        simpa only [KiltzBoxSpec.levelTable, KiltzBoxSpec.levelQuadForm, List.length_map,
          List.length_finRange, mul_comm S.d 4] using hsum
      · refine hqf_w _ ?_
        have hsum := quadBounded_sum ((List.finRange S.d).map fun i =>
          affSqToQuad S.dim (affVar S.dim (S.topVar i).val)) (M := 2) fun q hq => by
          rw [List.mem_map] at hq; obtain ⟨i, _, rfl⟩ := hq; exact quadBounded_affSqVar _ _
        have hlen : ((List.finRange S.d).map fun i => affSqToQuad S.dim (affVar S.dim (S.topVar i).val)).length = S.d := by simp
        rw [hlen] at hsum
        exact ⟨hsum.hl, hsum.hd, hsum.hc, hsum.hcr, hsum.hcb.trans (by omega),
          fun x hx => (hsum.hlb x hx).trans (by omega), fun x hx => (hsum.hdb x hx).trans (by omega),
          fun r hr x hx => (hsum.hcrb r hr x hx).trans (by omega)⟩
    have hcut_le : t.cutoff + 1 ≤ S.maxCutoffPlusOne := by
      simp only [KiltzBoxSpec.kiltzQuadTables, List.mem_append, List.mem_map, List.mem_finRange,
        true_and, List.mem_singleton] at ht
      rcases ht with ⟨ν, rfl⟩ | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hcut_w : ((encode t.cutoff).width : ℝ) ≤ overheadTwo (C_in + 15) n + 1 := by
      rw [width_encode_nat]; push_cast
      have h1 : (t.cutoff.size : ℝ) ≤ (S.maxCutoffPlusOne : ℝ) := by
        exact_mod_cast (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega : t.cutoff ≤ S.maxCutoffPlusOne)
      linarith only [h1, hmaxC]
    have hwt_len : t.weights.length = t.cutoff + 1 := (S.kiltzQuadTables_valid_basic hM1).2.1 t ht
    have hwt_bd : ∀ z ∈ t.weights, z.natAbs ≤ p ^ e := fun z hz => by
      have h := (S.kiltzQuadTables_valid_basic hM1).2.2.1 t ht z hz
      exact_mod_cast (Int.abs_eq_natAbs z ▸ h : (z.natAbs : ℤ) ≤ (p ^ e : ℕ))
    have hwt_w : ((encode t.weights).width : ℝ) ≤ overheadTwo (2 * C_in + 25) n := by
      have hw := width_encode_list_le t.weights (w := (max (p ^ e) 1).size + 5) fun z hz =>
        (width_encode_int_le z).trans (by
          have : z.natAbs.size ≤ (max (p ^ e) 1).size := Nat.size_le_size ((hwt_bd z hz).trans (le_max_left _ _))
          omega)
      rw [hwt_len] at hw
      have h1 : ((encode t.weights).width : ℝ) ≤ (S.maxCutoffPlusOne : ℝ) * (((max (p ^ e) 1).size : ℝ) + 6) + 1 := by
        exact_mod_cast hw.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcut_le) _)
      have h1o : (1 : ℝ) ≤ overheadTwo C_in n := one_le_overheadTwo (by linarith only [B.hC])
      have h8o : (8 : ℝ) ≤ overheadTwo 10 n := by
        have : (8 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
        exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsq4]))
      have hm1 : ((max (p ^ e) 1).size : ℝ) + 6 ≤ 7 * overheadTwo C_in n := by linarith only [B.hM0_sz, h1o]
      have hprod := mul_le_mul hmaxC hm1 (by positivity) (overheadTwo_pos _ _).le
      have h1op : (1 : ℝ) ≤ overheadTwo (C_in + 15) n * overheadTwo C_in n :=
        one_le_mul_of_one_le_of_one_le (one_le_overheadTwo (by linarith only [B.hC])) h1o
      calc ((encode t.weights).width : ℝ) ≤ 8 * (overheadTwo (C_in + 15) n * overheadTwo C_in n) := by linarith only [h1, hprod, h1op]
        _ ≤ overheadTwo 10 n * (overheadTwo (C_in + 15) n * overheadTwo C_in n) :=
            mul_le_mul_of_nonneg_right h8o (mul_nonneg (overheadTwo_pos _ _).le (overheadTwo_pos _ _).le)
        _ = overheadTwo (2 * C_in + 25) n := by rw [overheadTwo_mul, overheadTwo_mul]; congr 1; ring
    rw [henc]; push_cast
    have h20 := overheadTwo_mono (n := n) (show (20 : ℝ) ≤ 2 * C_in + 25 by linarith only [B.hC])
    have h15 := overheadTwo_mono (n := n) (show C_in + 15 ≤ 2 * C_in + 25 by linarith only [B.hC])
    have h1o : (1 : ℝ) ≤ overheadTwo (2 * C_in + 25) n := one_le_overheadTwo (by linarith only [B.hC])
    have h6o : (6 : ℝ) ≤ overheadTwo 15 n := by
      have : (6 : ℝ) ≤ (2 : ℝ) ^ (15 : ℝ) := by norm_num
      exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsq4]))
    calc _ ≤ 6 * overheadTwo (2 * C_in + 25) n := by linarith only [hqf, hcut_w, hwt_w, h20, h15, h1o]
      _ ≤ overheadTwo 15 n * overheadTwo (2 * C_in + 25) n := mul_le_mul_of_nonneg_right h6o (overheadTwo_pos _ _).le
      _ = overheadTwo (2 * C_in + 40) n := by rw [overheadTwo_mul]; congr 1; ring
  have hqt_len : (S.kiltzQuadTables (p ^ e)).length = gTwo n + 1 := by rw [S.kiltzQuadTables_length, B.hg]
  have hgen : ∀ l : List QuadTableData, (∀ t ∈ l, t ∈ S.kiltzQuadTables (p ^ e)) →
      ((encode l).width : ℝ) ≤ (l.length : ℝ) * (overheadTwo (2 * C_in + 40) n + 1) + 1 := by
    intro l hl; induction l with
    | nil =>
      have h0 : (encode ([] : List QuadTableData)).width = 1 := by decide
      rw [h0]; simp
    | cons t rs ih =>
      have hw : (encode (t :: rs)).width = (encode t).width + (encode rs).width + 1 := rfl
      rw [hw]; simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := htab_w t (hl t List.mem_cons_self)
      have h2 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      rw [add_mul, one_mul]; linarith only [h1, h2]
  have hsum := hgen (S.kiltzQuadTables (p ^ e)) fun _ h => h
  rw [hqt_len] at hsum
  have hg_sq : (gTwo n : ℝ) ≤ 2 * √(n : ℝ) := by
    have hcl : (Nat.clog 2 n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self (n := n)).le
    linarith only [gTwo_le_two_sqrt_clog hn4, Real.sqrt_le_sqrt hcl]
  have hlen_ov : ((gTwo n + 1 : ℕ) : ℝ) * 2 + 1 ≤ overheadTwo 10 n := by
    refine poly_le_overheadTwo hn ?_
    have h1 : √(n : ℝ) ≤ (n : ℝ) := by nlinarith only [hnsq, hsq4]
    have h2 : √(n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [h1, hsq4]
    push_cast; linarith only [hg_sq, h2, hsq4]
  have h1o : (1 : ℝ) ≤ overheadTwo (2 * C_in + 40) n := one_le_overheadTwo (by linarith only [B.hC])
  calc ((encode (S.kiltzQuadTables (p ^ e))).width : ℝ)
      ≤ (((gTwo n + 1 : ℕ) : ℝ) * 2 + 1) * overheadTwo (2 * C_in + 40) n := by
        have h2' : overheadTwo (2 * C_in + 40) n + 1 ≤ 2 * overheadTwo (2 * C_in + 40) n := by linarith only [h1o]
        have hm := mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg (α := ℝ) (gTwo n + 1))
        nlinarith only [hsum, hm, h1o]
    _ ≤ overheadTwo 10 n * overheadTwo (2 * C_in + 40) n := mul_le_mul_of_nonneg_right hlen_ov (overheadTwo_pos _ _).le
    _ = overheadTwo (2 * C_in + 50) n := by rw [overheadTwo_mul]; congr 1; ring

end LHalf2.ExactSumTM
