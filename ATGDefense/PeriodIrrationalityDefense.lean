import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem T: Elliptic Period Irrationality Exponent = 2 & Simultaneous Diophantine Bounds

Formalizes the Diophantine resilience of elliptic-curve periods against super-fast
continued-fraction giant steps and multi-period simultaneous alignment shortcuts,
parameterized over the OpenAI `382.md` Diophantine interfaces (zero global axioms):

1. `IrrationalityExpTwo` & `SimultaneousPeriodDiophantine`: explicit `Prop`-valued
   interface structures (zero global axioms).
2. `cf_next_denom_le` (**Theorem T1**): consecutive continued-fraction convergent
   denominators satisfy `q_{k+1} < (1 / c) * q_k ^ (1 + ε)` — no Liouville giant-step jumps.
3. `cf_denom_tower_bound` & `cf_steps_needed_lb` (**Theorem T2**): exact closed-form
   doubly-exponential envelope `q k ≤ (M * q 0) ^ (β ^ k)` with `M = A ^ (1 / (β - 1))`
   and logarithmic step-count lower bound `Real.log Y ≤ β ^ K * Real.log (M * q 0)`.
4. `cf_convergent_tower_bound`: end-to-end composition of Theorems T1 and T2 on any
   continued-fraction convergent sequence for an `IrrationalityExpTwo` period.
5. `simultaneous_period_alignment_denom_lb` (**Theorem T3**) &
   `simultaneous_period_alignment_half_dim_lb`: exponential-in-`d` denominator wall
   `(c / δ) ^ (d / (1 + d * ε)) ≤ q` (and `(c / δ) ^ (d / 2) ≤ q`) for simultaneously
   aligning `d` elliptic periods within tolerance `δ`.
-/

namespace ATGDefense

/-- OpenAI `382.md` Diophantine interface: an elliptic-curve period `α : ℝ` has
irrationality exponent `2` (no super-quadratic rational approximations). -/
structure IrrationalityExpTwo (α : ℝ) : Prop where
  bound :
    ∀ ε : ℝ, 0 < ε →
      ∃ c : ℝ, 0 < c ∧
        ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
          c / (q : ℝ) ^ (2 + ε) ≤ |α - (p : ℝ) / (q : ℝ)|

/-- OpenAI `382.md` simultaneous Diophantine approximation interface for `d` real periods. -/
structure SimultaneousPeriodDiophantine {d : ℕ} (x : Fin d → ℝ) : Prop where
  bound :
    ∀ ε : ℝ, 0 < ε →
      ∃ c : ℝ, 0 < c ∧
        ∀ (q : ℕ), 1 ≤ q → ∀ (p : Fin d → ℤ),
          ∃ i : Fin d,
            c / (q : ℝ) ^ ((1 : ℝ) / (d : ℝ) + ε) ≤ |(q : ℝ) * x i - (p i : ℝ)|

/-- **Theorem T1 (No Liouville Giant-Step Jumps on Elliptic Periods):**
If `α` has irrationality exponent `2`, then for every `ε > 0` there exists `c > 0`
(independent of the convergent index) such that any consecutive convergent denominators
satisfying `|α - p_k / q_k| < 1 / (q_k * q_{k+1})` obey `q_{k+1} < (1 / c) * q_k ^ (1 + ε)`. -/
theorem cf_next_denom_le
    {α : ℝ} (hα : IrrationalityExpTwo α) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p_k : ℤ) (q_k q_next : ℕ), 1 ≤ q_k → 1 ≤ q_next →
        |α - (p_k : ℝ) / (q_k : ℝ)| < 1 / ((q_k : ℝ) * (q_next : ℝ)) →
        (q_next : ℝ) < (1 / c) * (q_k : ℝ) ^ (1 + ε) := by
  obtain ⟨c, hc, hbound⟩ := hα.bound ε hε
  refine ⟨c, hc, fun p_k q_k q_next hqk hqn hcf => ?_⟩
  have hqk_pos : (0 : ℝ) < (q_k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqn_pos : (0 : ℝ) < (q_next : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_pos : (0 : ℝ) < (q_k : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hqk_pos (1 + ε)
  have hpow : (q_k : ℝ) ^ (2 + ε) = (q_k : ℝ) * (q_k : ℝ) ^ (1 + ε) := by
    rw [show (2 : ℝ) + ε = 1 + (1 + ε) by ring, Real.rpow_add hqk_pos, Real.rpow_one]
  have hlt : c / ((q_k : ℝ) * (q_k : ℝ) ^ (1 + ε)) < 1 / ((q_k : ℝ) * (q_next : ℝ)) := by
    rw [← hpow]
    exact lt_of_le_of_lt (hbound p_k q_k hqk) hcf
  have hmul :
      c * ((q_k : ℝ) * (q_next : ℝ)) < 1 * ((q_k : ℝ) * (q_k : ℝ) ^ (1 + ε)) :=
    (div_lt_div_iff₀ (mul_pos hqk_pos hpow_pos) (mul_pos hqk_pos hqn_pos)).mp hlt
  have hcancel : c * (q_next : ℝ) < (q_k : ℝ) ^ (1 + ε) := by
    apply lt_of_mul_lt_mul_left _ hqk_pos.le
    linarith
  rw [one_div, inv_mul_eq_div, lt_div_iff₀ hc]
  linarith

/-- Exact scaling invariant for `cf_denom_tower_bound`: setting `M = A ^ (1 / (β - 1))`
gives `M * A = M ^ β`, so `M * q k ≤ (M * q 0) ^ (β ^ k)` holds with zero extra factors. -/
private lemma cf_denom_tower_invariant
    {q : ℕ → ℝ} {A β : ℝ} (hA : 1 ≤ A) (hβ : 1 < β)
    (hq_nonneg : ∀ k, 0 ≤ q k) (hstep : ∀ k, q (k + 1) ≤ A * (q k) ^ β) :
    ∀ k : ℕ,
      A ^ (1 / (β - 1)) * q k ≤ (A ^ (1 / (β - 1)) * q 0) ^ (β ^ k) := by
  set M : ℝ := A ^ (1 / (β - 1))
  have hA_pos : 0 < A := by linarith
  have hβ_sub : 0 < β - 1 := by linarith
  have hβ_pos : 0 < β := by linarith
  have hM_nonneg : 0 ≤ M := Real.rpow_nonneg hA_pos.le _
  have hMA : M * A = M ^ β := by
    change A ^ (1 / (β - 1)) * A = (A ^ (1 / (β - 1))) ^ β
    rw [← Real.rpow_mul hA_pos.le, ← Real.rpow_add_one hA_pos.ne']
    congr 1
    field_simp [ne_of_gt hβ_sub]
    ring
  intro k
  induction k with
  | zero =>
    rw [pow_zero, Real.rpow_one]
  | succ k ih =>
    calc
      M * q (k + 1) ≤ M * (A * (q k) ^ β) :=
        mul_le_mul_of_nonneg_left (hstep k) hM_nonneg
      _ = (M * A) * (q k) ^ β := by ring
      _ = M ^ β * (q k) ^ β := by rw [hMA]
      _ = (M * q k) ^ β := (Real.mul_rpow hM_nonneg (hq_nonneg k)).symm
      _ ≤ ((M * q 0) ^ (β ^ k)) ^ β :=
        Real.rpow_le_rpow (mul_nonneg hM_nonneg (hq_nonneg k)) ih hβ_pos.le
      _ = (M * q 0) ^ (β ^ k * β) :=
        (Real.rpow_mul (mul_nonneg hM_nonneg (hq_nonneg 0)) _ _).symm
      _ = (M * q 0) ^ (β ^ (k + 1)) := by rw [pow_succ]

/-- **Theorem T2 (Exact Continued-Fraction Denominator Tower Bound):**
Any non-negative sequence satisfying `q (k + 1) ≤ A * (q k) ^ β` (`1 ≤ A`, `1 < β`) obeys
the exact closed-form bound `q k ≤ (A ^ (1 / (β - 1)) * q 0) ^ (β ^ k)`. -/
theorem cf_denom_tower_bound
    {q : ℕ → ℝ} {A β : ℝ} (hA : 1 ≤ A) (hβ : 1 < β)
    (hq_nonneg : ∀ k, 0 ≤ q k) (hstep : ∀ k, q (k + 1) ≤ A * (q k) ^ β) (k : ℕ) :
    q k ≤ (A ^ (1 / (β - 1)) * q 0) ^ (β ^ k) := by
  have hM_ge : 1 ≤ A ^ (1 / (β - 1)) :=
    Real.one_le_rpow hA (div_nonneg zero_le_one (by linarith))
  calc
    q k = 1 * q k := (one_mul _).symm
    _ ≤ A ^ (1 / (β - 1)) * q k := mul_le_mul_of_nonneg_right hM_ge (hq_nonneg k)
    _ ≤ (A ^ (1 / (β - 1)) * q 0) ^ (β ^ k) :=
      cf_denom_tower_invariant hA hβ hq_nonneg hstep k

/-- **Corollary T2' (Logarithmic Step-Count Lower Bound):**
Reaching target scale `Y ≤ q K` requires `Real.log Y ≤ β ^ K * Real.log (M * q 0)`,
so no single giant continued-fraction step can jump to `Y`. -/
theorem cf_steps_needed_lb
    {q : ℕ → ℝ} {A β Y : ℝ} {K : ℕ}
    (hA : 1 ≤ A) (hβ : 1 < β) (hq0 : 1 ≤ q 0) (hq_nonneg : ∀ k, 0 ≤ q k)
    (hstep : ∀ k, q (k + 1) ≤ A * (q k) ^ β) (hY : 0 < Y) (hYK : Y ≤ q K) :
    Real.log Y ≤ (β ^ K) * Real.log (A ^ (1 / (β - 1)) * q 0) := by
  have hM_ge : 1 ≤ A ^ (1 / (β - 1)) :=
    Real.one_le_rpow hA (div_nonneg zero_le_one (by linarith))
  have hMq0_pos : 0 < A ^ (1 / (β - 1)) * q 0 := by nlinarith
  have hbound : q K ≤ (A ^ (1 / (β - 1)) * q 0) ^ (β ^ K) :=
    cf_denom_tower_bound hA hβ hq_nonneg hstep K
  calc
    Real.log Y ≤ Real.log ((A ^ (1 / (β - 1)) * q 0) ^ (β ^ K)) :=
      Real.log_le_log hY (le_trans hYK hbound)
    _ = (β ^ K) * Real.log (A ^ (1 / (β - 1)) * q 0) :=
      Real.log_rpow hMq0_pos (β ^ K)

/-- End-to-end composition of Theorems T1 and T2 for any convergent sequence `(p, q)` of
an elliptic period with irrationality exponent `2`. -/
theorem cf_convergent_tower_bound
    {α : ℝ} (hα : IrrationalityExpTwo α) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (p : ℕ → ℤ) (q : ℕ → ℕ),
        (∀ k, 1 ≤ q k) →
        (∀ k, |α - (p k : ℝ) / (q k : ℝ)| < 1 / ((q k : ℝ) * (q (k + 1) : ℝ))) →
        (∀ k, (q k : ℝ) ≤ (M * (q 0 : ℝ)) ^ ((1 + ε) ^ k)) ∧
        (∀ (K : ℕ) (Y : ℝ), 0 < Y → Y ≤ (q K : ℝ) →
          Real.log Y ≤ ((1 + ε) ^ K) * Real.log (M * (q 0 : ℝ))) := by
  obtain ⟨c, hc, hcf⟩ := cf_next_denom_le hα hε
  set A : ℝ := max 1 (1 / c)
  have hA : 1 ≤ A := le_max_left 1 (1 / c)
  have hβ : 1 < 1 + ε := by linarith
  have hsub : (1 + ε) - 1 = ε := by ring
  refine ⟨A ^ (1 / ε), Real.one_le_rpow hA (div_nonneg zero_le_one hε.le), fun p q hq hconv => ?_⟩
  have hq_nonneg : ∀ k, (0 : ℝ) ≤ (q k : ℝ) := fun k => Nat.cast_nonneg (q k)
  have hq0 : (1 : ℝ) ≤ (q 0 : ℝ) := by exact_mod_cast hq 0
  have hstep : ∀ k, (q (k + 1) : ℝ) ≤ A * (q k : ℝ) ^ (1 + ε) := fun k => by
    have hlt := hcf (p k) (q k) (q (k + 1)) (hq k) (hq (k + 1)) (hconv k)
    have hpow_nn : (0 : ℝ) ≤ (q k : ℝ) ^ (1 + ε) := Real.rpow_nonneg (hq_nonneg k) _
    exact le_trans hlt.le (mul_le_mul_of_nonneg_right (le_max_right 1 (1 / c)) hpow_nn)
  refine ⟨fun k => ?_, fun K Y hY hYK => ?_⟩
  · simpa [hsub] using
      cf_denom_tower_bound (q := fun n => (q n : ℝ)) hA hβ hq_nonneg hstep k
  · simpa [hsub] using
      cf_steps_needed_lb (q := fun n => (q n : ℝ)) hA hβ hq0 hq_nonneg hstep hY hYK

/-- **Theorem T3 (Exponential-in-`d` Denominator Wall for Simultaneous Period Alignment):**
If `d ≥ 1` elliptic periods `x : Fin d → ℝ` satisfy `SimultaneousPeriodDiophantine x`,
then for every `ε > 0` there exists `c > 0` such that simultaneously aligning all `d`
periods within tolerance `δ > 0` forces denominator `q ≥ (c / δ) ^ (d / (1 + d * ε))`. -/
theorem simultaneous_period_alignment_denom_lb
    {d : ℕ} (hd : 1 ≤ d) {x : Fin d → ℝ} (hx : SimultaneousPeriodDiophantine x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (δ : ℝ), 0 < δ → ∀ (q : ℕ), 1 ≤ q → ∀ (p : Fin d → ℤ),
        (∀ i : Fin d, |(q : ℝ) * x i - (p i : ℝ)| ≤ δ) →
        (c / δ) ^ ((d : ℝ) / (1 + (d : ℝ) * ε)) ≤ (q : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := hx.bound ε hε
  refine ⟨c, hc, fun δ hδ q hq p halign => ?_⟩
  obtain ⟨i, hi⟩ := hbound q hq p
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdenom_pos : (0 : ℝ) < 1 + (d : ℝ) * ε := by positivity
  have hexp_pos : (0 : ℝ) < (d : ℝ) / (1 + (d : ℝ) * ε) := div_pos hd_pos hdenom_pos
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ ((1 : ℝ) / (d : ℝ) + ε) :=
    Real.rpow_pos_of_pos hq_pos _
  have hle_δ : c / (q : ℝ) ^ ((1 : ℝ) / (d : ℝ) + ε) ≤ δ := le_trans hi (halign i)
  have hcd_le : c / δ ≤ (q : ℝ) ^ ((1 : ℝ) / (d : ℝ) + ε) := by
    rw [div_le_iff₀ hδ]
    have hmul : c ≤ δ * (q : ℝ) ^ ((1 : ℝ) / (d : ℝ) + ε) :=
      (div_le_iff₀ hpow_pos).mp hle_δ
    linarith
  have hinv :
      ((1 : ℝ) / (d : ℝ) + ε) * ((d : ℝ) / (1 + (d : ℝ) * ε)) = 1 := by
    field_simp [ne_of_gt hd_pos, ne_of_gt hdenom_pos]
  calc
    (c / δ) ^ ((d : ℝ) / (1 + (d : ℝ) * ε))
        ≤ ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ) + ε)) ^ ((d : ℝ) / (1 + (d : ℝ) * ε)) :=
      Real.rpow_le_rpow (div_nonneg hc.le hδ.le) hcd_le hexp_pos.le
    _ = (q : ℝ) ^ (((1 : ℝ) / (d : ℝ) + ε) * ((d : ℝ) / (1 + (d : ℝ) * ε))) :=
      (Real.rpow_mul hq_pos.le _ _).symm
    _ = (q : ℝ) ^ (1 : ℝ) := by rw [hinv]
    _ = (q : ℝ) := Real.rpow_one (q : ℝ)

/-- Concrete `ε = 1 / d` specialization of Theorem T3: simultaneously aligning `d ≥ 1`
elliptic periods within tolerance `δ > 0` forces `q ≥ (c / δ) ^ (d / 2)`. -/
theorem simultaneous_period_alignment_half_dim_lb
    {d : ℕ} (hd : 1 ≤ d) {x : Fin d → ℝ} (hx : SimultaneousPeriodDiophantine x) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (δ : ℝ), 0 < δ → ∀ (q : ℕ), 1 ≤ q → ∀ (p : Fin d → ℤ),
        (∀ i : Fin d, |(q : ℝ) * x i - (p i : ℝ)| ≤ δ) →
        (c / δ) ^ ((d : ℝ) / 2) ≤ (q : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨c, hc, hlb⟩ :=
    simultaneous_period_alignment_denom_lb hd hx (div_pos one_pos hd_pos)
  have hexp : (d : ℝ) / (1 + (d : ℝ) * (1 / (d : ℝ))) = (d : ℝ) / 2 := by
    field_simp [ne_of_gt hd_pos]
    ring
  refine ⟨c, hc, fun δ hδ q hq p halign => ?_⟩
  rw [← hexp]
  exact hlb δ hδ q hq p halign

end ATGDefense
