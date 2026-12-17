import LHalf2CompactV4.AlphaWeylBarriers
import LHalf2CompactV4.KappaIndefiniteBarriers

/-!
# Game 2 Barriers Beyond `c = 2` (`LHalf2CompactV4.Main`)

Unconditional Lean 4 (`v4.30.0-rc2`) formalization of our Game 2 structural barriers
closing both recursive multidimensional Weyl-sum renormalization (`α < 1/2`) and
indefinite/harmonic weight constructions (`κ < 2`):

- **Theorem P (`AlphaWeylBarriers`):** Exact parallelotope full recurrence
  `Tfull k L = (1 + 2 * L) ^ k`, facets-only exact `d!` destruction
  `2 ^ k * k! * C(L, k) ≤ Tfac k L`, fixed-order peeling equivalence `Tpeel L k L = (1 + 2 * L) ^ k`,
  universal scale-entropy conservation `M ^ (d * log_M(log_2 Y)) = (log_2 Y) ^ d`, and
  Heisenberg giant-step floor `e ≤ c / log c`.
- **Theorem Q (`KappaIndefiniteBarriers`):** Non-split Pell cone quasi-isometry
  `v^2 ≤ u₀^2 * (v^2 - D * w^2)`, indefinite phase + positive-damping `L < (B-1)^2 / 8`
  aliasing barrier (`exp(-ε(v^2+w^2)) < exp(-ε(2L))` for all `ε > 0`), generalized
  arbitrary-weight covering bound `d * (B/2)^2 ≤ H` for any `w : (Fin d → ℤ) → ℂ`,
  `κ-α` positivity conservation (`2√(1·1) = 2`), and multi-D hyperbolic orbit explosion.
-/

namespace LHalf2CompactV4.Main

open LHalf2CompactV4.AlphaWeylBarriers
open LHalf2CompactV4.KappaIndefiniteBarriers

/-- **Theorem P (Alpha / Multidimensional Box Weyl-Sum Barriers):** -/
theorem theorem_P_alpha_barriers :
    (∀ k L : ℕ, Tfull k L = (1 + 2 * L) ^ k) ∧
    (∀ k L : ℕ, 2 ^ k * Nat.factorial k * Nat.choose L k ≤ Tfac k L) ∧
    (∀ L k : ℕ, Tpeel L k L = (1 + 2 * L) ^ k) ∧
    (∀ {M Y d : ℝ}, 1 < M → 2 ≤ Y → 0 < d →
      M ^ (d * Real.logb M (Real.logb 2 Y)) = (Real.logb 2 Y) ^ d) ∧
    (∀ {c : ℝ}, 1 < c → Real.exp 1 ≤ c / Real.log c) :=
  ⟨Tfull_eq, Tfac_ge_factorial_choose, Tpeel_eq,
   fun hM hY hd => scale_entropy_conservation hM hY hd,
   fun hc => heisenberg_giant_step_floor hc⟩

/-- **Theorem Q1 (Pell Quasi-Isometry & Indefinite Phase Aliasing Barrier):** -/
theorem theorem_Q1_pell_and_indefinite_aliasing
    {D u₀ t₀ v w : ℤ} (hD : 0 < D) (hu : 1 ≤ u₀) (ht : 1 ≤ t₀)
    (hpell : u₀ ^ 2 - D * t₀ ^ 2 = 1) (hv : 0 ≤ v) (hw0 : 0 ≤ u₀ * w) (hw : u₀ * w ≤ t₀ * v)
    {B L : ℕ} (hB : 2 ≤ B) (hBL : 8 * L < (B - 1) ^ 2)
    {v' w' : ℤ} (hmod : ((v' - w' : ℤ) : ZMod B) = ((B / 2 : ℕ) : ZMod B))
    (hprod : 1 ≤ v' * w') {ε : ℝ} (hε : 0 < ε) :
    (v ^ 2 ≤ u₀ ^ 2 * (v ^ 2 - D * w ^ 2) ∧ v ^ 2 - D * w ^ 2 ≤ v ^ 2) ∧
    ((B / 2 : ℕ) : ℤ) ^ 2 + 2 ≤ v' ^ 2 + w' ^ 2 ∧
    Real.exp (-ε * ((v' : ℝ) ^ 2 + (w' : ℝ) ^ 2)) < Real.exp (-ε * (2 * (L : ℝ))) :=
  ⟨pell_cone_quasi_isometry hD hu ht hpell hv hw0 hw,
   indefinite_aliasing_norm_lb hB hmod hprod,
   indefinite_damping_suppresses_signal hB hBL hmod hprod hε⟩

/-- **Theorem Q2 (Arbitrary-Weight Covering Bound, `κ-α` Conservation & Orbit Explosion):** -/
theorem theorem_Q2_arbitrary_weight_and_conservation
    {B d H : ℕ} (hB : 2 ≤ B) (S : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℂ)
    (hsupp : ∀ x ∈ S, ∑ i : Fin d, (x i).natAbs ^ 2 ≤ H)
    (hsum : ∀ z : Fin d → ZMod B,
      (∑ x ∈ S.filter (fun x => ∀ i, (x i : ZMod B) = z i), w x) = 1) :
    d * (B / 2) ^ 2 ≤ H ∧
    (2 * Real.sqrt (1 * 1) = 2 ∧ 2 * Real.sqrt (2 * (1 / 2 : ℝ)) = 2 ∧
      2 * Real.sqrt (1 * (3 / 2 : ℝ)) = Real.sqrt 6 ∧ (2 : ℝ) < Real.sqrt 6) ∧
    (∀ B' d' : ℕ, 5 ≤ B' → 2 ≤ d' → (B' + 1) / 2 < Nat.choose ((B' + 1) / 2 + d' - 1) d') :=
  ⟨arbitrary_weight_covering_lb hB S w hsupp hsum,
   kappa_alpha_positivity_conservation,
   fun _ _ hB' hd' => hyperbolic_orbit_count_gt_of_dim_ge_two hB' hd'⟩

end LHalf2CompactV4.Main
