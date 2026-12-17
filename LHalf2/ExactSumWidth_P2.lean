import LHalf2.ExactSumWidth_P1

/-!
# Encoding Width Bound for Kiltz Affine Intervals (`ExactSumWidth_P2`)

Helper module for `ExactSumWidth`: proves `width_encode_affIntervals_le`.
-/

namespace LHalf2.ExactSumTM

open Finset BigOperators Real
open ECSolve.TraceCRT.BinaryPT
open ECIdentity.Rate
open Sqrt12.PTKit Sqrt12.NodeTypes Sqrt12.QuadFormBuild
open LHalf2.RateTwo LHalf2.SingleLevelLayout

private lemma rowAff_coeffs_bound (S : KiltzBoxSpec) (i : Fin S.d) :
    (S.rowAff i).coeffs.length ≤ S.dim ∧
    (S.rowAff i).const.natAbs ≤ (S.g + 1) * (S.Y * (S.A + 1)) ∧
    ∀ x ∈ (S.rowAff i).coeffs, x.natAbs ≤ (S.g + 1) * (S.Y * (S.A + 1)) := by
  have hstep : ∀ (ν : Fin S.g),
      let f := affScale S.dim ((S.B : ℤ) ^ ν.val)
        (affAdd S.dim (affVar S.dim (S.vVar ν i).val)
          (affScale S.dim (S.A : ℤ) (affVar S.dim (S.wVar ν i).val)))
      f.const.natAbs ≤ S.Y * (S.A + 1) ∧ ∀ x ∈ f.coeffs, x.natAbs ≤ S.Y * (S.A + 1) := fun ν => by
    have hBpow : S.B ^ ν.val ≤ S.Y := Nat.pow_le_pow_right (by unfold KiltzBoxSpec.B; omega) ν.isLt.le
    have hv : ∀ k : ℕ, ((affVar S.dim (S.vVar ν i).val).coeffs.getD k 0).natAbs ≤ 1 := fun k =>
      getD_int_natAbs_le (fun x hx => by simp only [affVar, List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; split_ifs <;> decide) k
    have hw : ∀ k : ℕ, ((affVar S.dim (S.wVar ν i).val).coeffs.getD k 0).natAbs ≤ 1 := fun k =>
      getD_int_natAbs_le (fun x hx => by simp only [affVar, List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; split_ifs <;> decide) k
    refine ⟨by simp [affScale, affAdd, affVar], fun x hx => ?_⟩
    simp only [affScale, List.mem_ofFn] at hx; obtain ⟨k, rfl⟩ := hx
    have hk : ((affAdd S.dim (affVar S.dim (S.vVar ν i).val)
        (affScale S.dim (S.A : ℤ) (affVar S.dim (S.wVar ν i).val))).coeffs.getD k.val 0).natAbs ≤ S.A + 1 := by
      apply getD_int_natAbs_le; intro y hy
      simp only [affAdd, List.mem_ofFn] at hy; obtain ⟨j, rfl⟩ := hy
      have h1 := hv j.val
      have h2 : ((affScale S.dim (S.A : ℤ) (affVar S.dim (S.wVar ν i).val)).coeffs.getD j.val 0).natAbs ≤ S.A := by
        apply getD_int_natAbs_le; intro u hu
        simp only [affScale, List.mem_ofFn] at hu; obtain ⟨r, rfl⟩ := hu
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact (Nat.mul_le_mul_left S.A (hw r.val)).trans_eq (Nat.mul_one _)
      exact (Int.natAbs_add_le _ _).trans (by omega)
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; exact Nat.mul_le_mul hBpow hk
  have hfold : ∀ (l : List (Fin S.g)) (acc : AffForm) (K : ℕ),
      acc.const.natAbs ≤ K → (∀ x ∈ acc.coeffs, x.natAbs ≤ K) →
      let r := l.foldl (fun a ν => affAdd S.dim a (affScale S.dim ((S.B : ℤ) ^ ν.val)
        (affAdd S.dim (affVar S.dim (S.vVar ν i).val)
          (affScale S.dim (S.A : ℤ) (affVar S.dim (S.wVar ν i).val))))) acc
      r.const.natAbs ≤ K + l.length * (S.Y * (S.A + 1)) ∧
      ∀ x ∈ r.coeffs, x.natAbs ≤ K + l.length * (S.Y * (S.A + 1)) := by
    intro l; induction l with
    | nil => intro acc K hc hx; exact ⟨by simpa using hc, by simpa using hx⟩
    | cons ν rs ih =>
      intro acc K hc hx; have hs := hstep ν
      have h1 := ih (affAdd S.dim acc _) (K + S.Y * (S.A + 1))
        ((Int.natAbs_add_le _ _).trans (Nat.add_le_add hc hs.1))
        (fun x hx' => by
          simp only [affAdd, List.mem_ofFn] at hx'; obtain ⟨k, rfl⟩ := hx'
          exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (getD_int_natAbs_le hx _) (getD_int_natAbs_le hs.2 _)))
      have hK : K + S.Y * (S.A + 1) + rs.length * (S.Y * (S.A + 1)) =
          K + (rs.length + 1) * (S.Y * (S.A + 1)) := by ring
      simpa only [List.foldl_cons, List.length_cons, hK] using h1
  have hdig := hfold (List.finRange S.g) (affZero S.dim) 0 (by simp [affZero])
    (fun x hx => by simp only [affZero, List.mem_replicate] at hx; simp [hx.2])
  simp only [List.length_finRange, Nat.zero_add] at hdig
  have htop : (affScale S.dim (S.Y : ℤ) (affVar S.dim (S.topVar i).val)).const.natAbs ≤ S.Y * (S.A + 1) ∧
      ∀ x ∈ (affScale S.dim (S.Y : ℤ) (affVar S.dim (S.topVar i).val)).coeffs, x.natAbs ≤ S.Y * (S.A + 1) := by
    refine ⟨by simp [affScale, affVar], fun x hx => ?_⟩
    simp only [affScale, List.mem_ofFn] at hx; obtain ⟨k, rfl⟩ := hx
    have hk : ((affVar S.dim (S.topVar i).val).coeffs.getD k.val 0).natAbs ≤ 1 :=
      getD_int_natAbs_le (fun y hy => by simp only [affVar, List.mem_ofFn] at hy; obtain ⟨j, rfl⟩ := hy; split_ifs <;> decide) k.val
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left _ hk).trans (Nat.mul_le_mul_left _ (by omega))
  refine ⟨by simp [KiltzBoxSpec.rowAff, affAdd], ?_, ?_⟩
  · exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add hdig.1 htop.1).trans_eq (by ring))
  · intro x hx; simp only [KiltzBoxSpec.rowAff, affAdd, List.mem_ofFn] at hx; obtain ⟨k, rfl⟩ := hx
    exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add (getD_int_natAbs_le hdig.2 _)
      (getD_int_natAbs_le htop.2 _)).trans_eq (by ring))

theorem width_encode_affIntervals_le {n : ℕ} (hn : 16 ≤ n) {C_in : ℝ} {S : KiltzBoxSpec}
    {p e m : ℕ} {fRem : List ℕ} {bases : List BaseTermData} {totalExpBound : ℕ}
    (B : KiltzBoxInputBudget n C_in S p e m fRem bases totalExpBound) :
    ((encode S.kiltzAffIntervals).width : ℝ) ≤ overheadTwo 20 n := by
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have hdim_le : (S.dim : ℝ) ≤ 15 * √(n : ℝ) := dim_kiltz_le_sqrt hn4 S B.hd B.hg
  have hY_sz : (YTwo n).size ≤ 3 * n := by
    have hgb := (grouped_bounds_two hn1).2
    have h1 : logb 2 (YTwo n : ℝ) ≤ (n : ℝ) + 4 * √(n : ℝ) + 6 := by
      have hd1 : (1 : ℝ) ≤ (dTwo n : ℝ) := by exact_mod_cast tuning_two.dim_pos hn1
      linarith only [hgb, div_le_self (Nat.cast_nonneg (α := ℝ) n) hd1]
    have hsq_n : √(n : ℝ) ≤ (n : ℝ) / 4 := by nlinarith only [hnsq, hsq4]
    have hlt : (YTwo n : ℝ) < (2 : ℝ) ^ (3 * n : ℕ) := by
      have hYp : (0 : ℝ) < (YTwo n : ℝ) := by exact_mod_cast YTwo_pos n
      rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hYp, ← Real.rpow_natCast]
      have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith only [h1, hsq_n, hn16])
    exact Nat.size_le.mpr (by exact_mod_cast hlt)
  have hM_sz : ((S.g + 1) * (S.Y * (S.A + 1))).size ≤ 7 * n := by
    have hA1 : 1 ≤ ATwo n := Nat.one_le_pow _ _ (by decide)
    have hA_le : S.A + 1 ≤ BTwo n := by rw [B.hA]; unfold BTwo; nlinarith only [hA1]
    have hB_le : BTwo n ≤ YTwo n := by
      unfold YTwo
      have hg1 : 1 ≤ gTwo n := Nat.ceil_pos.mpr (div_pos (aTwo_pos hn1) (by exact_mod_cast tuning_two.dim_pos hn1))
      exact le_trans (by simp) (Nat.pow_le_pow_right (by unfold BTwo; omega) hg1)
    have hg_le : S.g + 1 ≤ 2 ^ n := by
      have h1 : (gTwo n : ℝ) ≤ 2 * √(n : ℝ) := by
        have hcl : (Nat.clog 2 n : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self (n := n)).le
        linarith only [gTwo_le_two_sqrt_clog hn4, Real.sqrt_le_sqrt hcl]
      have h2 : gTwo n + 1 ≤ n := by
        have hsq_n : √(n : ℝ) ≤ (n : ℝ) / 4 := by nlinarith only [hnsq, hsq4]
        have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact_mod_cast (show (gTwo n : ℝ) + 1 ≤ (n : ℝ) by linarith only [h1, hsq_n, hn16])
      rw [B.hg]; exact h2.trans (Nat.lt_two_pow_self (n := n)).le
    have hSY : S.Y = YTwo n := by unfold KiltzBoxSpec.Y KiltzBoxSpec.B YTwo BTwo; rw [B.hA, B.hg]
    apply Nat.size_le.mpr
    have h1 : S.Y * (S.A + 1) ≤ YTwo n * YTwo n := by rw [hSY]; exact Nat.mul_le_mul_left _ (hA_le.trans hB_le)
    have h2 : YTwo n < 2 ^ (3 * n) := (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) hY_sz)
    calc (S.g + 1) * (S.Y * (S.A + 1)) ≤ 2 ^ n * (YTwo n * YTwo n) := Nat.mul_le_mul hg_le h1
      _ < 2 ^ n * (2 ^ (3 * n) * 2 ^ (3 * n)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' h2 h2) (Nat.two_pow_pos n)
      _ = 2 ^ (7 * n) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hiv_w : ∀ iv ∈ S.kiltzAffIntervals, (encode iv).width ≤ (S.dim + 3) * (7 * n + 6) + 20 := fun iv hiv => by
    simp only [KiltzBoxSpec.kiltzAffIntervals, List.mem_ofFn] at hiv; obtain ⟨i, rfl⟩ := hiv
    obtain ⟨hlen, hcb, hxb⟩ := rowAff_coeffs_bound S i
    have henc : (encode (AffIntervalData.mk (S.rowAff i).const (S.rowAff i).coeffs (S.lo i) (S.hi i - S.lo i).toNat)).width =
        ((encode (S.rowAff i).const).width + (encode (S.rowAff i).coeffs).width + 1) +
        ((encode (S.lo i)).width + (encode (S.hi i - S.lo i).toNat).width + 1) + 1 := rfl
    have hc : (encode (S.rowAff i).const).width ≤ 7 * n + 5 :=
      (width_encode_int_le _).trans (by have := (Nat.size_le_size hcb).trans hM_sz; omega)
    have hcs : (encode (S.rowAff i).coeffs).width ≤ S.dim * (7 * n + 6) + 1 :=
      (width_encode_list_le _ (w := 7 * n + 5) fun x hx =>
        (width_encode_int_le x).trans (by have := (Nat.size_le_size (hxb x hx)).trans hM_sz; omega)).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)
    have hlo : (encode (S.lo i)).width ≤ 3 * n + 5 :=
      (width_encode_int_le _).trans (by have := (Nat.size_le_size (B.hlo_abs i)).trans hY_sz; omega)
    have hln : (encode (S.hi i - S.lo i).toNat).width ≤ 3 * n + 1 := by
      rw [width_encode_nat]; have := (Nat.size_le_size (B.hlen_le i)).trans hY_sz; omega
    have hdist : (S.dim + 3) * (7 * n + 6) = S.dim * (7 * n + 6) + 21 * n + 18 := by ring
    rw [henc]; omega
  have hw := width_encode_list_le S.kiltzAffIntervals (w := (S.dim + 3) * (7 * n + 6) + 20) hiv_w
  have hlen : S.kiltzAffIntervals.length = dTwo n := by simp [KiltzBoxSpec.kiltzAffIntervals, B.hd]
  rw [hlen] at hw
  have hw_r : ((encode S.kiltzAffIntervals).width : ℝ) ≤
      (dTwo n : ℝ) * (((S.dim : ℝ) + 3) * (7 * (n : ℝ) + 6) + 21) + 1 := by exact_mod_cast hw
  have hd3 := dTwo_le_three_sqrt hn4
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdim_b : (S.dim : ℝ) + 3 ≤ 16 * √(n : ℝ) := by linarith only [hdim_le, hsq4]
  have hprod1 : ((S.dim : ℝ) + 3) * (7 * (n : ℝ) + 6) ≤ 16 * √(n : ℝ) * (8 * (n : ℝ)) :=
    mul_le_mul hdim_b (by linarith only [hn16]) (by positivity) (by positivity)
  have hprod2 : (dTwo n : ℝ) * (((S.dim : ℝ) + 3) * (7 * (n : ℝ) + 6) + 21) ≤
      3 * √(n : ℝ) * (128 * √(n : ℝ) * (n : ℝ) + 21) :=
    mul_le_mul hd3 (by linarith only [hprod1]) (by positivity) (by positivity)
  have heq : 3 * √(n : ℝ) * (128 * √(n : ℝ) * (n : ℝ) + 21) = 384 * (n : ℝ) ^ 2 + 63 * √(n : ℝ) := by
    linear_combination 384 * (n : ℝ) * hnsq
  have hsq_n : √(n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : √(n : ℝ) ≤ (n : ℝ) := by nlinarith only [hnsq, hsq4]
    nlinarith only [this, hsq4]
  have h24n : 24 * (n : ℝ) ^ 2 ≤ overheadTwo 10 n := poly_le_overheadTwo hn le_rfl
  have h20 : (20 : ℝ) ≤ overheadTwo 10 n := by
    have : (20 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
    exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsq4]))
  calc ((encode S.kiltzAffIntervals).width : ℝ) ≤ 20 * (24 * (n : ℝ) ^ 2) := by
        nlinarith only [hw_r, hprod2, heq, hsq_n, hn16]
    _ ≤ overheadTwo 10 n * overheadTwo 10 n := mul_le_mul h20 h24n (by positivity) (overheadTwo_pos _ _).le
    _ = overheadTwo 20 n := by rw [overheadTwo_mul]; norm_num

end LHalf2.ExactSumTM
