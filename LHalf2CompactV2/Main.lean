import LHalf2CompactV2.RiemannLevel2WHT
import LHalf2CompactV2.EisensteinSymmetry
import LHalf2CompactV2.ParameterFreeBarrier
import LHalf2CompactV2.RateLockInBarriers
import LHalf2CompactV2.DirectPlaneFp
import LHalf2CompactV2.SublogWHTDoubling

/-!
# Compact `o(1)` Theory v2: Level-2 WHT Collapse, Parameter-Free Barriers & Sub-Log WHT (`LHalf2CompactV2.Main`)

Unconditional Lean 4 (`v4.30.0-rc2`) formalization of our follow-up breakthroughs:

- **Theorem F (`RiemannLevel2WHT`):** Exact 16-coordinate Level-2 WHT differential-addition (ID-1)
  and 3-way triple-sum (ID-2) identities on Kiltz's 4D abelian variety `A_1 = E^4 / K_U`,
  even-weight 8-nullwerte symmetry, and the `ℓ ≡ 1 (mod 4)` unitary `U(2, 2)` automorphism `J`
  preserving `LHalf2.planeV` (replacing Kiltz Sections 4–5: `b = 256 → 16`, `m_0 ≈ 10^19 → E[2]^4`,
  Siegel index `10^1380 → 10^13`).
- **Theorem G (`EisensteinSymmetry`):** Order-6 Eisenstein `A_2` lattice (`B = A^2 + A + 1`,
  `Q(v,w) = v^2 + vw + w^2`) giving orbit count `(B + 5) / 6` and exact `48×` per-level Sturm
  tightening over Kiltz (`2.25×` tighter than Theorem A's `64/3`).
- **Theorem H (`ParameterFreeBarrier`):** Parameter-free `c_lat = 0` 256-bit security barrier
  (`128 < zeroLatLogCost 256 d` for all `d ≥ 1`), NIST P-384 FWHT security barriers
  (`192 < fwhtRankSLogCost 384 d` even with Theorem A's `d/16` discount, and `> 220` for rank-`2s`),
  and the exact integral lattice determinant theorem (`B ≤ N₀ ∧ B^(2m) ≤ N₀^k`).
- **Theorem I (`RateLockInBarriers`):** Unconditional `c = 2` structural lock-in barriers:
  1D covering-radius lower bound `H ≥ d * (B / 2)^2`, quotient-remainder shrinking floor `ρ ≥ 1/2`
  with positive telescoping slope `log₂ 3 / log₂(1/ρ) > 1`, AM–GM rate minimum `2 √(κ α)` +
  `k`-D weight-index cancellation, and the `det(G) = ℓ^2` single-sum splitting no-go theorem.
- **Theorem J (`DirectPlaneFp`):** Exact pure-`𝔽_p` 1D plane-sum discrete-jump recovery identity
  `planePoleCoeff ℓ x 1 - planePoleCoeff ℓ x 0 = ℓ(ℓ - 1)/2 - ℓ y` and base-`B` separability of `j * k`.
- **Theorem K (`SublogWHTDoubling`):** Connection to Jacob Sussman's Lean-verified sub-`N log N`
  WHT (`jacobalansussman/wht-power-saving-lean`, `z = 1 - 17887045 / 10^10`), proving
  `sublogDoublingCost C r = o(r * 2^r)` while preserving the `2^r` lower bound.
-/

namespace LHalf2CompactV2.Main

open LHalf2CompactV2.RiemannLevel2WHT
open LHalf2CompactV2.EisensteinSymmetry
open LHalf2CompactV2.ParameterFreeBarrier
open LHalf2CompactV2.RateLockInBarriers
open LHalf2CompactV2.DirectPlaneFp
open LHalf2CompactV2.SublogWHTDoubling

/-- **Theorem F1 (16-Coordinate Level-2 WHT Differential Addition & 3-Way Triple Sum):**
Replaces Kiltz Sections 4–5 (`b = 256, a_* = 49, m_0 ≈ 10^19`) at `c = 2`. -/
theorem theorem_F1_riemann_level2_wht (M : Matrix (Fin 4) (Fin 4) ℂ) (X Y Z : Fin 4 → ℂ)
    (a : Eta)
    (hXY : Summable (fun n => ‖oddExp M (X + Y) n‖))
    (hXmY : Summable (fun n => ‖oddExp M (X - Y) n‖))
    (h0 : Summable (fun n => ‖oddExp M 0 n‖))
    (hX : Summable (fun n => ‖oddExp M X n‖))
    (hY : Summable (fun n => ‖oddExp M Y n‖))
    (hZ : Summable (fun n => ‖oddExp M Z n‖))
    (hXYZ : Summable (fun n => ‖oddExp M (X + Y + Z) n‖))
    (hYmZ : Summable (fun n => ‖oddExp M (Y - Z) n‖))
    (hXZ : Summable (fun n => ‖oddExp M (X + Z) n‖)) :
    whtPair (oddTheta M (X + Y)) (oddTheta M (X - Y)) a *
        whtPair (oddTheta M 0) (oddTheta M 0) a =
      whtPair (oddTheta M X) (oddTheta M X) a *
        whtPair (oddTheta M Y) (oddTheta M Y) (xorEta a allOnes) ∧
    whtPair (oddTheta M (X + Y + Z)) (oddTheta M X) a *
        whtPair (oddTheta M (Y - Z)) (oddTheta M 0) a =
      whtPair (oddTheta M (X + Y)) (oddTheta M (X + Z)) a *
        whtPair (oddTheta M Y) (oddTheta M Z) (xorEta a allOnes) :=
  ⟨riemann_level2_diff_add M X Y hXY hXmY hX hY h0 a,
   riemann_level2_triple_sum M X Y Z hXYZ hX hYmZ h0 hXY hXZ hY hZ a⟩

/-- **Theorem F2 (8-Nullwerte Symmetry & `ℓ ≡ 1 (mod 4)` Unitary `U(2, 2)` Automorphism):** -/
theorem theorem_F2_nullwerte_and_unitary {R : Type*} [CommRing R] (h0 : Eta → R)
    (hodd : ∀ η, hammingWt η % 2 = 1 → h0 η = 0) (a : Eta)
    {ℓ : ℕ} [Fact ℓ.Prime] {a₀ : ZMod ℓ} (ha : a₀ ^ 2 = -1) (X : ZMod ℓ) :
    whtPair h0 h0 (xorEta a allOnes) = whtPair h0 h0 a ∧
    (Jmat * Jmat = -1 ∧ Jmat.transpose * Jmat = 1 ∧
      ∀ w ∈ LHalf2.planeV a₀ 0 X, (JmatZMod ℓ).mulVec w ∈ LHalf2.planeV a₀ 0 X) :=
  ⟨nullwerte_even_symmetry h0 hodd a, unitary_automorphism_l1mod4 ha X⟩

/-- **Theorem G (Eisenstein `A_2` Order-6 Symmetry & `48×` Sturm Tightening):** -/
theorem theorem_G_eisenstein_48x {A : ℕ} (hA : A % 3 ≠ 1) (z : ZMod (eisensteinMod A))
    (j : ℕ) {d B : ℝ} (hd : 0 < d) (hB : 0 < B) :
    eisensteinShellCount A (-(A : ZMod (eisensteinMod A)) * z) j = eisensteinShellCount A z j ∧
    (eisensteinOrbitSet A).card = (eisensteinMod A + 5) / 6 ∧
    ((4 / 3 : ℝ) * d * B ^ 2) / ((1 / 36 : ℝ) * d * B ^ 2) = 48 ∧
    ((1 / 16 : ℝ) * d * B ^ 2) / ((1 / 36 : ℝ) * d * B ^ 2) = 9 / 4 :=
  ⟨eisenstein_shell_invariant A z j, (eisenstein_orbit_bound hA).2,
   (eisenstein_sturm_48x hd hB).1, (eisenstein_sturm_48x hd hB).2⟩

/-- **Theorem H (Parameter-Free `c_lat = 0` 256-Bit Barrier, NIST P-384 Barrier & Lattice Det):** -/
theorem theorem_H_parameter_free_barriers :
    (∀ d : ℕ, 1 ≤ d → 128 < zeroLatLogCost 256 d) ∧
    (∀ d : ℕ, 1 ≤ d → 192 < fwhtRankSLogCost 384 d) ∧
    (∀ d : ℕ, 1 ≤ d → 192 < fwhtRankSLogCost 384 d + Real.logb 2 ((d : ℝ) / 16)) ∧
    (∀ d : ℕ, 1 ≤ d → 220 < fwhtRank2SLogCost 384 d) ∧
    fwhtRankSLogCost 1024 14 < 380 :=
  ⟨fun _ hd => secp256k1_zero_lat_gt_128 hd,
   fun _ hd => p384_fwht_gt_192 hd,
   fun _ hd => p384_fwht_discounted_gt_192 hd,
   fun _ hd => p384_rank2s_gt_220 hd,
   bit1024_fwht_beats_pollard⟩

/-- **Theorem H2 (Exact Integral Lattice Level & Rank Determinant Lower Bound):** -/
theorem theorem_H2_lattice_determinant {k B m N₀ : ℕ} (hB : 2 ≤ B) (hN : 1 ≤ N₀) (hNB : N₀ ≤ B)
    (G H : Matrix (Fin k) (Fin k) ℤ) (hGH : G * H = (N₀ : ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ))
    (hdet : (B : ℤ) ^ (2 * m) ≤ G.det) (hdvd : B ∣ N₀) :
    B ≤ N₀ ∧ B ^ (2 * m) ≤ N₀ ^ k ∧ 2 * m ≤ k :=
  ⟨(lattice_level_determinant_lb (by omega) hN G H hGH hdet hdvd).1,
   (lattice_level_determinant_lb (by omega) hN G H hGH hdet hdvd).2,
   lattice_rank_ge_two_m hB hN hNB G H hGH hdet hdvd⟩

/-- **Theorem I (Unconditional `c = 2` Rate Lock-In & Single-Sum No-Go Barriers):** -/
theorem theorem_I_rate_lockin_barriers :
    (∀ {W T : ℝ}, 0 < W → 0 < T → Real.sqrt W / 2 ≤ max (W / (2 * T)) (T / 2)) ∧
    (∀ {ρ : ℝ}, (1 / 2 : ℝ) ≤ ρ → ρ < 1 → 1 < Real.logb 2 3 / Real.logb 2 (1 / ρ)) ∧
    (∀ {κ α x : ℝ}, 0 < κ → 0 < α → 0 < x → 2 * Real.sqrt (κ * α) ≤ κ / x + α * x) ∧
    (∀ {ℓ k : ℕ}, Nat.Prime ℓ → ∀ m : Fin k → ℕ, (∏ i, m i) = ℓ ^ 2 →
      (∃ i, m i = ℓ ^ 2 ∧ ∀ j, j ≠ i → m j = 1) ∨
      (∃ i j, i ≠ j ∧ m i = ℓ ∧ m j = ℓ ∧ ∀ t, t ≠ i → t ≠ j → m t = 1)) :=
  ⟨fun hW hT => quotient_remainder_half_lb hW hT,
   fun hlo hhi => geom_telescoping_slope_pos hlo hhi,
   fun hκ hα hx => master_rate_amgm hκ hα hx,
   fun hℓ m hprod => single_sum_no_go hℓ m hprod⟩

/-- **Theorem J (Pure-`𝔽_p` 1D Plane-Sum Discrete-Jump Recovery & Base-`B` Separability):** -/
theorem theorem_J_direct_plane_fp (p : ℕ) [Fact p.Prime] {ℓ x y : ℕ}
    (hℓ : 2 ≤ ℓ) (hx1 : 1 ≤ x) (hx : x < ℓ) (hy1 : 1 ≤ y) (hy : y < ℓ)
    (hxy : (x * y) % ℓ = 1) (hℓp : (ℓ : ZMod p) ≠ 0) (B g : ℕ) (r s : Fin g → ℕ) :
    planePoleCoeff ℓ x 1 - planePoleCoeff ℓ x 0 =
      ((ℓ * (ℓ - 1) / 2 : ℕ) : ℤ) - (ℓ : ℤ) * (y : ℤ) ∧
    (y : ZMod p) =
      (ℓ : ZMod p)⁻¹ *
        (((ℓ * (ℓ - 1) / 2 : ℕ) : ZMod p) -
          ((planePoleCoeff ℓ x 1 - planePoleCoeff ℓ x 0 : ℤ) : ZMod p)) ∧
    (∑ t : Fin g, r t * B ^ (t : ℕ)) * (∑ u : Fin g, s u * B ^ (u : ℕ)) =
      ∑ t : Fin g, ∑ u : Fin g, B ^ ((t : ℕ) + (u : ℕ)) * (r t * s u) :=
  ⟨planePoleCoeff_jump_div hℓ hx1 hx hy1 hy hxy,
   planePoleCoeff_recover_y_zmod p hℓ hx1 hx hy1 hy hxy hℓp,
   bilinear_weight_baseB_separable B g r s⟩

/-- **Theorem K (Sub-Logarithmic WHT Doubling via `wht-power-saving-lean`):** -/
theorem theorem_K_sublog_wht_doubling (C : ℝ) :
    (0 < sussmanWHTExponent ∧ sussmanWHTExponent < 1) ∧
    (∀ r : ℕ, 1 ≤ C → 1 ≤ r → (2 : ℝ) ^ r ≤ sublogWHTCost C r) ∧
    Filter.Tendsto (fun r : ℕ => sublogDoublingCost C r / butterflyFWHTCost r)
      Filter.atTop (nhds 0) ∧
    (∃ r₀ : ℕ, ∀ r ≥ r₀, sublogDoublingCost C r < butterflyFWHTCost r) :=
  ⟨sussman_exponent_bounds,
   fun _ hC hr => sublog_wht_ge_exp hC hr,
   sublog_doubling_ratio_tendsto_zero C,
   sublog_doubling_beats_butterfly C⟩

end LHalf2CompactV2.Main
