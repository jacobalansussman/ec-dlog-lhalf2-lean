import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Theorem E: Exact 256-Bit Structural Lower-Bound Barrier & 512/1024-Bit Crossover

Even for the idealized paradigm lower-bound log-cost function (with zero Engine A /
abelian-scheme overhead, zero Appendix E overhead, zero period inflation, and minimal
`2^(c_lat * 3d)` parity cost):
- For `n = 256` (secp256k1), EVERY dimension `d ≥ 1` and EVERY `c_lat ≥ 1` satisfies
  `135 < paradigmLogCost 256 c_lat d` (strictly worse than Pollard's rho `2^128`).
- At `n = 512` (NIST P-521, Pollard's rho = `2^256`) and `d = 11`:
  `paradigmLogCost 512 1 11 < 200` and `paradigmLogCost 512 2 11 < 233`.
- At `n = 1024` (Pollard's rho = `2^512`) and `d = 11`:
  even with `c_lat = 4`, `paradigmLogCost 1024 4 11 < 405`.
-/

namespace LHalf2Compact.Secp256k1Barrier

open Real

/-- Idealized paradigm lower-bound log₂-cost function. -/
noncomputable def paradigmLogCost (n : ℕ) (c_lat : ℝ) (d : ℕ) : ℝ :=
  2 * ((n : ℝ) / (d : ℝ)) + (d : ℝ) * Real.logb 2 (1 + 2 * ((n : ℝ) / (d : ℝ))) +
    c_lat * 3 * (d : ℝ)

private lemma logb_two_two : Real.logb 2 2 = 1 := by
  rw [← Real.log_div_log, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

private lemma div_le_logb_two_of_pow_le {x : ℝ} {p q : ℕ} (hq : 0 < q)
    (h : (2 : ℝ) ^ p ≤ x ^ q) : (p : ℝ) / (q : ℝ) ≤ Real.logb 2 x := by
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h
  rw [Real.logb_pow, Real.logb_pow, logb_two_two, mul_one] at hlog
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < q)).mpr (by linarith only [hlog])

private lemma logb_two_le_div_of_pow_le {x : ℝ} (hx : 0 < x) {p q : ℕ} (hq : 0 < q)
    (h : x ^ q ≤ (2 : ℝ) ^ p) : Real.logb 2 x ≤ (p : ℝ) / (q : ℝ) := by
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h
  rw [Real.logb_pow, Real.logb_pow, logb_two_two, mul_one] at hlog
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < q)).mpr (by linarith only [hlog])

private lemma paradigmLogCost_mono_c {n d : ℕ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    paradigmLogCost n c₁ d ≤ paradigmLogCost n c₂ d := by
  unfold paradigmLogCost
  have h : c₁ * 3 * (d : ℝ) ≤ c₂ * 3 * (d : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by norm_num)) (Nat.cast_nonneg d)
  linarith only [h]

private lemma secp256k1_log_lb {d b p q : ℕ} (hd : 1 ≤ d) (hdb : d ≤ b) (hq : 0 < q)
    (hpow : (2 : ℝ) ^ p ≤ (1 + 2 * ((256 : ℝ) / (b : ℝ))) ^ q) :
    (p : ℝ) / (q : ℝ) ≤ Real.logb 2 (1 + 2 * ((256 : ℝ) / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hb_pos : (0 : ℝ) < b := by
    have : 1 ≤ b := hd.trans hdb
    exact_mod_cast this
  have hdb' : (d : ℝ) ≤ b := by exact_mod_cast hdb
  have hdiv : (256 : ℝ) / (b : ℝ) ≤ (256 : ℝ) / (d : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hd_pos hdb'
  have harg : 1 + 2 * ((256 : ℝ) / (b : ℝ)) ≤ 1 + 2 * ((256 : ℝ) / (d : ℝ)) := by linarith only [hdiv]
  exact div_le_logb_two_of_pow_le hq
    (hpow.trans (pow_le_pow_left₀ (by positivity) harg q))

private lemma secp256k1_c1_of_log_lb {d : ℕ} {L : ℝ} (hd : 1 ≤ d)
    (hL : L ≤ Real.logb 2 (1 + 2 * ((256 : ℝ) / (d : ℝ))))
    (hquad : 135 * (d : ℝ) < 512 + (L + 3) * (d : ℝ) ^ 2) :
    135 < paradigmLogCost 256 1 d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hmul : (d : ℝ) * L ≤ (d : ℝ) * Real.logb 2 (1 + 2 * ((256 : ℝ) / (d : ℝ))) :=
    mul_le_mul_of_nonneg_left hL hd_pos.le
  have hdiv : 135 < 2 * ((256 : ℝ) / (d : ℝ)) + (d : ℝ) * L + 1 * 3 * (d : ℝ) := by
    have h1 : 135 * (d : ℝ) < (2 * ((256 : ℝ) / (d : ℝ)) + (d : ℝ) * L + 1 * 3 * (d : ℝ)) * (d : ℝ) := by
      have heq : (2 * ((256 : ℝ) / (d : ℝ)) + (d : ℝ) * L + 1 * 3 * (d : ℝ)) * (d : ℝ) =
          512 + (L + 3) * (d : ℝ) ^ 2 := by
        field_simp
        ring
      linarith only [hquad, heq]
    nlinarith only [h1, hd_pos]
  unfold paradigmLogCost
  norm_num at hdiv ⊢
  linarith only [hdiv, hmul]

private lemma secp256k1_c1_gt_135 {d : ℕ} (hd : 1 ≤ d) :
    135 < paradigmLogCost 256 1 d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases h8 : d ≤ 8
  · have hL := secp256k1_log_lb (b := 8) (p := 6) (q := 1) hd h8 (by decide) (by norm_num)
    refine secp256k1_c1_of_log_lb hd hL ?_
    nlinarith only [sq_nonneg ((d : ℝ) - 15 / 2)]
  · by_cases h9 : d = 9
    · subst h9
      have hL := secp256k1_log_lb (b := 9) (p := 23) (q := 4) (by decide) le_rfl (by decide)
        (by norm_num)
      exact secp256k1_c1_of_log_lb (by decide) hL (by norm_num)
    · by_cases h11 : d ≤ 11
      · have h10 : (10 : ℝ) ≤ d := by exact_mod_cast (show 10 ≤ d by omega)
        have hL := secp256k1_log_lb (b := 11) (p := 11) (q := 2) hd h11 (by decide) (by norm_num)
        refine secp256k1_c1_of_log_lb hd hL ?_
        nlinarith only [h10, sq_nonneg ((d : ℝ) - 10)]
      · by_cases h16 : d ≤ 16
        · have h12 : (12 : ℝ) ≤ d := by exact_mod_cast (show 12 ≤ d by omega)
          have hL := secp256k1_log_lb (b := 16) (p := 5) (q := 1) hd h16 (by decide) (by norm_num)
          refine secp256k1_c1_of_log_lb hd hL ?_
          nlinarith only [h12, sq_nonneg ((d : ℝ) - 12)]
        · by_cases h22 : d ≤ 22
          · have h17 : (17 : ℝ) ≤ d := by exact_mod_cast (show 17 ≤ d by omega)
            have hL := secp256k1_log_lb (b := 22) (p := 4) (q := 1) hd h22 (by decide)
              (by norm_num)
            refine secp256k1_c1_of_log_lb hd hL ?_
            nlinarith only [h17, sq_nonneg ((d : ℝ) - 17)]
          · by_cases h44 : d ≤ 44
            · have h23 : (23 : ℝ) ≤ d := by exact_mod_cast (show 23 ≤ d by omega)
              have hL := secp256k1_log_lb (b := 44) (p := 3) (q := 1) hd h44 (by decide)
                (by norm_num)
              refine secp256k1_c1_of_log_lb hd hL ?_
              nlinarith only [h23, sq_nonneg ((d : ℝ) - 23)]
            · have h45 : (45 : ℝ) ≤ d := by exact_mod_cast (show 45 ≤ d by omega)
              have hterm1 : 0 < 2 * ((256 : ℝ) / (d : ℝ)) := by positivity
              have hlog_nonneg : 0 ≤ Real.logb 2 (1 + 2 * ((256 : ℝ) / (d : ℝ))) :=
                Real.logb_nonneg (by norm_num) (by linarith only [hterm1])
              have hterm2 : 0 ≤ (d : ℝ) * Real.logb 2 (1 + 2 * ((256 : ℝ) / (d : ℝ))) :=
                mul_nonneg hd_pos.le hlog_nonneg
              unfold paradigmLogCost
              norm_num
              linarith only [h45, hterm1, hterm2]

/-- **Theorem E.1 (Exact 256-Bit Structural Barrier):**
For `n = 256` (secp256k1), EVERY dimension `d ≥ 1` and ANY lattice overhead `c_lat ≥ 1`
incurs idealized log₂-cost strictly exceeding `135` (over 7 bits slower than Pollard's rho `2^128`). -/
theorem secp256k1_floor_gt_135 {d : ℕ} {c_lat : ℝ} (hd : 1 ≤ d) (hc : 1 ≤ c_lat) :
    135 < paradigmLogCost 256 c_lat d :=
  (secp256k1_c1_gt_135 hd).trans_le (paradigmLogCost_mono_c hc)

/-- Immediate corollary: secp256k1 strictly exceeds Pollard's rho `2^128` for every `d ≥ 1`. -/
theorem secp256k1_floor_gt_128 {d : ℕ} {c_lat : ℝ} (hd : 1 ≤ d) (hc : 1 ≤ c_lat) :
    128 < paradigmLogCost 256 c_lat d := by
  have h := secp256k1_floor_gt_135 hd hc
  linarith only [h]

/-- **Theorem E.2 (512-Bit / NIST P-521 Crossover):**
At `n = 512` (Pollard's rho = `2^256`) and `d = 11`:
- For `c_lat = 1`: `paradigmLogCost 512 1 11 < 200` (> 56 bits faster than Pollard's rho).
- For `c_lat = 2`: `paradigmLogCost 512 2 11 < 233` (> 23 bits faster than Pollard's rho). -/
theorem p521_beats_pollard_rho :
    paradigmLogCost 512 1 11 < 200 ∧ paradigmLogCost 512 2 11 < 233 := by
  have hlog : Real.logb 2 (1 + 2 * ((512 : ℝ) / (11 : ℝ))) ≤ (20 : ℝ) / 3 := by
    refine logb_two_le_div_of_pow_le (p := 20) (q := 3) (by positivity) (by decide) ?_
    norm_num
  unfold paradigmLogCost
  constructor <;> · norm_num; linarith only [hlog]

/-- **Theorem E.3 (1024-Bit Crossover):**
At `n = 1024` (Pollard's rho = `2^512`) and `d = 11`, even with `c_lat = 4`,
`paradigmLogCost 1024 4 11 < 405` (> 107 bits faster than Pollard's rho). -/
theorem bit1024_beats_pollard_rho :
    paradigmLogCost 1024 4 11 < 405 := by
  have hlog : Real.logb 2 (1 + 2 * ((1024 : ℝ) / (11 : ℝ))) ≤ (23 : ℝ) / 3 := by
    refine logb_two_le_div_of_pow_le (p := 23) (q := 3) (by positivity) (by decide) ?_
    norm_num
  unfold paradigmLogCost
  norm_num
  linarith only [hlog]

end LHalf2Compact.Secp256k1Barrier
