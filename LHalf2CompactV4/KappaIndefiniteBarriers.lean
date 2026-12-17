import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Theorem Q: Indefinite / Pell / Aliasing / Arbitrary-Weight Barriers Blocking `κ < 2`

Formalizes four unconditional barriers blocking sub-`2` rate exponents (`κ < 2`) via
indefinite forms, Pell cones, complex/signed weights, or multi-dimensional hyperbolic orbits:
1. `pell_cone_quasi_isometry` & `pell_cone_quasi_isometry_real`:
   Non-split Pell fundamental-unit cone quasi-isometry locking `v^2 - D w^2` within a constant
   factor `u₀^2` of `v^2`.
2. `indefinite_aliasing_norm_lb`, `indefinite_alias_beats_signal`, &
   `indefinite_damping_suppresses_signal`:
   Indefinite-phase aliasing lower bound showing any real positive damping `e^{-ε(v^2+w^2)}`
   strictly suppresses the target signal relative to the aliased hyperbola whenever
   `8 * L < (B - 1)^2`.
3. `arbitrary_weight_covering_lb`:
   Generalized `Ω(d B^2)` covering-radius lower bound for completely arbitrary complex weights
   `w : (Fin d → ℤ) → ℂ` (ruling out spherical harmonics, polynomials, Dirichlet characters,
   and arbitrary non-radial weight tables).
4. `kappa_alpha_positivity_conservation`, `hyperbolic_orbit_count_ge`,
   `hyperbolic_orbit_count_dim2`, & `hyperbolic_orbit_count_gt_of_dim_ge_two`:
   Exact `κ-α` positivity-constraint conservation law (`2√(1·1) = 2`, `2√(2·1/2) = 2`,
   `2√(1·3/2) = √6 > 2`) and super-linear hyperbolic orbit-count explosion
   `C((B+1)/2 + d - 1, d)`.
-/

namespace LHalf2CompactV4.KappaIndefiniteBarriers

/-! ### Helper: `ZMod B` Half-Modulus Distance Lower Bound -/

lemma half_le_natAbs_of_zmod_eq {B : ℕ} (hB : 2 ≤ B) {x : ℤ}
    (hx : (x : ZMod B) = ((B / 2 : ℕ) : ZMod B)) :
    B / 2 ≤ x.natAbs := by
  have hdvd : (B : ℤ) ∣ x - ((B / 2 : ℕ) : ℤ) := by
    have h0 : ((x - ((B / 2 : ℕ) : ℤ) : ℤ) : ZMod B) = 0 := by
      simp only [Int.cast_sub, Int.cast_natCast]
      exact sub_eq_zero.mpr hx
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ B).mp h0
  rcases hdvd with ⟨q, hq⟩
  have h2 : 2 * ((B / 2 : ℕ) : ℤ) ≤ (B : ℤ) := by omega
  by_cases hq0 : 0 ≤ q
  · have hxge : ((B / 2 : ℕ) : ℤ) ≤ x := by nlinarith
    omega
  · have hqle : q ≤ -1 := by omega
    have hxle : x ≤ -((B / 2 : ℕ) : ℤ) := by nlinarith
    omega

/-! ### 1. Non-Split Pell Cone Quasi-Isometry -/

theorem pell_cone_quasi_isometry {D u₀ t₀ v w : ℤ}
    (hD : 0 < D) (_hu : 1 ≤ u₀) (ht : 1 ≤ t₀) (hpell : u₀ ^ 2 - D * t₀ ^ 2 = 1)
    (hv : 0 ≤ v) (hw_nonneg : 0 ≤ u₀ * w) (hw_le : u₀ * w ≤ t₀ * v) :
    v ^ 2 ≤ u₀ ^ 2 * (v ^ 2 - D * w ^ 2) ∧ v ^ 2 - D * w ^ 2 ≤ v ^ 2 := by
  have htv : 0 ≤ t₀ * v := mul_nonneg (by omega) hv
  have hsq : (u₀ * w) ^ 2 ≤ (t₀ * v) ^ 2 := by nlinarith [htv]
  have hDsq : D * (u₀ * w) ^ 2 ≤ D * (t₀ * v) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hD.le
  have hlo : v ^ 2 ≤ u₀ ^ 2 * (v ^ 2 - D * w ^ 2) := by
    have hid : u₀ ^ 2 * (v ^ 2 - D * w ^ 2) - v ^ 2 =
        (u₀ ^ 2 - D * t₀ ^ 2 - 1) * v ^ 2 + (D * (t₀ * v) ^ 2 - D * (u₀ * w) ^ 2) := by ring
    nlinarith [hid, hpell, hDsq]
  have hhi : v ^ 2 - D * w ^ 2 ≤ v ^ 2 := by
    nlinarith [sq_nonneg w, hD]
  exact ⟨hlo, hhi⟩

theorem pell_cone_quasi_isometry_real {D u₀ t₀ v w : ℤ}
    (hD : 0 < D) (hu : 1 ≤ u₀) (ht : 1 ≤ t₀) (hpell : u₀ ^ 2 - D * t₀ ^ 2 = 1)
    (hv : 0 ≤ v) (hw_nonneg : 0 ≤ u₀ * w) (hw_le : u₀ * w ≤ t₀ * v) :
    (v : ℝ) ^ 2 / (u₀ : ℝ) ^ 2 ≤ (v : ℝ) ^ 2 - (D : ℝ) * (w : ℝ) ^ 2 ∧
      (v : ℝ) ^ 2 - (D : ℝ) * (w : ℝ) ^ 2 ≤ (v : ℝ) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := pell_cone_quasi_isometry hD hu ht hpell hv hw_nonneg hw_le
  have hloR : (v : ℝ) ^ 2 ≤ (u₀ : ℝ) ^ 2 * ((v : ℝ) ^ 2 - (D : ℝ) * (w : ℝ) ^ 2) := by
    exact_mod_cast hlo
  have hhiR : (v : ℝ) ^ 2 - (D : ℝ) * (w : ℝ) ^ 2 ≤ (v : ℝ) ^ 2 := by
    exact_mod_cast hhi
  have huR : (0 : ℝ) < (u₀ : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (u₀ : ℝ) := by exact_mod_cast hu
    nlinarith
  refine ⟨?_, hhiR⟩
  rw [div_le_iff₀ huR]
  linarith [hloR]

/-! ### 2. Indefinite Phase + Real Positive-Damping Aliasing Barrier -/

theorem indefinite_aliasing_norm_lb {B : ℕ} (hB : 2 ≤ B) {v w : ℤ}
    (hres : ((v - w : ℤ) : ZMod B) = ((B / 2 : ℕ) : ZMod B))
    (hvw : 1 ≤ v * w) :
    ((B / 2 : ℕ) : ℤ) ^ 2 + 2 ≤ v ^ 2 + w ^ 2 := by
  have habs : B / 2 ≤ (v - w).natAbs := half_le_natAbs_of_zmod_eq hB hres
  have habsZ : ((B / 2 : ℕ) : ℤ) ≤ ((v - w).natAbs : ℤ) := by exact_mod_cast habs
  have hsq : ((B / 2 : ℕ) : ℤ) ^ 2 ≤ (v - w) ^ 2 := by
    calc ((B / 2 : ℕ) : ℤ) ^ 2
        ≤ ((v - w).natAbs : ℤ) ^ 2 := by nlinarith
      _ = (v - w) ^ 2 := Int.natAbs_sq (v - w)
  have hid : v ^ 2 + w ^ 2 = (v - w) ^ 2 + 2 * (v * w) := by ring
  linarith [hsq, hvw, hid]

theorem indefinite_alias_beats_signal {B L : ℕ} (hB : 2 ≤ B)
    (hL : 8 * L < (B - 1) ^ 2) :
    2 * L < (B / 2) ^ 2 + 2 := by
  have hhalf : B - 1 ≤ 2 * (B / 2) := by omega
  have hsq : (B - 1) ^ 2 ≤ 4 * (B / 2) ^ 2 := by
    calc (B - 1) ^ 2 ≤ (2 * (B / 2)) ^ 2 := Nat.pow_le_pow_left hhalf 2
      _ = 4 * (B / 2) ^ 2 := by ring
  omega

theorem indefinite_damping_suppresses_signal {B L : ℕ} (hB : 2 ≤ B)
    (hL : 8 * L < (B - 1) ^ 2) {v w : ℤ}
    (hres : ((v - w : ℤ) : ZMod B) = ((B / 2 : ℕ) : ZMod B))
    (hvw : 1 ≤ v * w) {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-ε * ((v : ℝ) ^ 2 + (w : ℝ) ^ 2)) < Real.exp (-ε * (2 * (L : ℝ))) := by
  have hnorm : ((B / 2 : ℕ) : ℤ) ^ 2 + 2 ≤ v ^ 2 + w ^ 2 :=
    indefinite_aliasing_norm_lb hB hres hvw
  have hbeat : 2 * L < (B / 2) ^ 2 + 2 := indefinite_alias_beats_signal hB hL
  have hnormR : ((B / 2 : ℕ) : ℝ) ^ 2 + 2 ≤ (v : ℝ) ^ 2 + (w : ℝ) ^ 2 := by
    have h := (Int.cast_le (R := ℝ)).mpr hnorm
    push_cast at h
    exact h
  have hbeatR : 2 * (L : ℝ) < ((B / 2 : ℕ) : ℝ) ^ 2 + 2 := by
    exact_mod_cast hbeat
  have hlt : 2 * (L : ℝ) < (v : ℝ) ^ 2 + (w : ℝ) ^ 2 := lt_of_lt_of_le hbeatR hnormR
  exact Real.exp_lt_exp.mpr (by nlinarith)

/-! ### 3. Generalized Arbitrary-Weight Covering Lower Bound -/

theorem arbitrary_weight_covering_lb {B d H : ℕ} (hB : 2 ≤ B)
    (S : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℂ)
    (hsupp : ∀ x ∈ S, ∑ i : Fin d, (x i).natAbs ^ 2 ≤ H)
    (hsum : ∀ z : Fin d → ZMod B,
      (∑ x ∈ S.filter (fun x => ∀ i, (x i : ZMod B) = z i), w x) = 1) :
    d * (B / 2) ^ 2 ≤ H := by
  let z₀ : Fin d → ZMod B := fun _ => ((B / 2 : ℕ) : ZMod B)
  have hne : ∑ x ∈ S.filter (fun x => ∀ i, (x i : ZMod B) = z₀ i), w x ≠ 0 := by
    rw [hsum z₀]
    exact one_ne_zero
  obtain ⟨x, hx_mem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.mem_filter] at hx_mem
  have hterm : ∀ i : Fin d, (B / 2) ^ 2 ≤ (x i).natAbs ^ 2 := fun i =>
    Nat.pow_le_pow_left (half_le_natAbs_of_zmod_eq hB (hx_mem.2 i)) 2
  have hlb : d * (B / 2) ^ 2 ≤ ∑ i : Fin d, (x i).natAbs ^ 2 := by
    calc d * (B / 2) ^ 2 = ∑ _i : Fin d, (B / 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin d, (x i).natAbs ^ 2 := Finset.sum_le_sum fun i _ => hterm i
  exact hlb.trans (hsupp x hx_mem.1)

/-! ### 4. `κ-α` Positivity-Constraint Conservation Law & Hyperbolic Orbit Count -/

theorem kappa_alpha_positivity_conservation :
    2 * Real.sqrt (1 * 1) = 2 ∧
      2 * Real.sqrt (2 * (1 / 2 : ℝ)) = 2 ∧
      2 * Real.sqrt (1 * (3 / 2 : ℝ)) = Real.sqrt 6 ∧
      2 < Real.sqrt 6 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · calc 2 * Real.sqrt (1 * (3 / 2 : ℝ))
        = Real.sqrt (2 ^ 2) * Real.sqrt (3 / 2) := by
          rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), one_mul]
      _ = Real.sqrt (2 ^ 2 * (3 / 2)) := by rw [← Real.sqrt_mul (by norm_num)]
      _ = Real.sqrt 6 := by norm_num
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

lemma choose_multiset_mono {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    m ≤ Nat.choose (m + d - 1) d := by
  induction d, hd using Nat.le_induction with
  | base =>
    simp [Nat.choose_one_right]
  | succ k hk ih =>
    have hsub : m + (k + 1) - 1 = (m + k - 1) + 1 := by omega
    rw [hsub, Nat.choose_succ_succ]
    omega

theorem hyperbolic_orbit_count_ge {B d : ℕ} (hB : 5 ≤ B) (hd : 1 ≤ d) :
    (B + 1) / 2 ≤ Nat.choose ((B + 1) / 2 + d - 1) d :=
  choose_multiset_mono (by omega) hd

theorem hyperbolic_orbit_count_dim2 {B : ℕ} :
    (B + 1) / 2 * ((B + 1) / 2 + 1) / 2 = Nat.choose ((B + 1) / 2 + 1) 2 := by
  rw [Nat.choose_two_right]
  simp [mul_comm]

theorem hyperbolic_orbit_count_gt_of_dim_ge_two {B d : ℕ} (hB : 5 ≤ B) (hd : 2 ≤ d) :
    (B + 1) / 2 < Nat.choose ((B + 1) / 2 + d - 1) d := by
  set m := (B + 1) / 2
  have hm : 3 ≤ m := by omega
  induction d, hd using Nat.le_induction with
  | base =>
    have h2 : m * (m + 1) / 2 = Nat.choose (m + 1) 2 := by
      rw [Nat.choose_two_right]; simp [mul_comm]
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub, ← h2]
    have hmul : 2 * m + 2 ≤ m * (m + 1) := by nlinarith
    omega
  | succ k hk ih =>
    have hsub : m + (k + 1) - 1 = (m + k - 1) + 1 := by omega
    rw [hsub, Nat.choose_succ_succ]
    omega

end LHalf2CompactV4.KappaIndefiniteBarriers
