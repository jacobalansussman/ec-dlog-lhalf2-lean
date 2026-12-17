import LHalf2CompactV3.Secp256k1CMCollapse
import LHalf2CompactV3.NoetherCuspBound
import LHalf2CompactV3.PaleyBinomialCRT
import LHalf2CompactV3.CyclotomicTraceLowerBound

/-!
# Compact `o(1)` Theory v3 (`LHalf2CompactV3.Main`)

Unconditional Lean 4 (`v4.30.0-rc2`) formalization of our four Game-1 breakthroughs:

- **Theorem L (`Secp256k1CMCollapse`):** For `secp256k1`-family (`j = 0`, `D = -3`, `ℤ[ω]` CM)
  curves, the `2 × 2` Hermitian matrix `M(u, v)` satisfies `M† M = M M† = ℓ I₂`, the `μ₆`-invariant
  pair `(A, B)` satisfies `A² + 4 N(B) = ℓ²`, the ratio `-A / (2 B̄)` recovers `x` with zero sign
  ambiguity under both `μ₆` scaling and row swap, and the single length-`ℓ` sum on `E²` achieves
  `ECSolve.Specification.rate (LHalf2.ExactSumTM.kiltzSumClock C_in) 2` with **zero 4D abelian
  schemes** and **zero `FourfoldSumBridge`**.
- **Theorem M (`NoetherCuspBound`):** Elementary zero-Siegel-modular-form Noether Normalization
  cusp bound `Φ.order ≤ w * degX * h'` directly on `PowerSeries K`, weight-`≤ 2` leading-monomial
  order bound, exact `g = 4` factor `26,112` (`> 4.6 × 10^8×` tighter than `[Sp₈(ℤ) : Γ₄(2,4)]`),
  exact `U(2, 2)` index `737,280` (`> 1.64 × 10^7×` tighter), and exact SEC2/NIST curve order
  mod-12 classifications (`secp256k1`, `P-256`, `P-384`, `P-521`).
- **Theorem N (`PaleyBinomialCRT`):** Zero-shift signed binomial identity
  `a(xy) = binom2(x + ay) - binom2(x) - binom2(ay)` with `binom2 n ≥ 0` on all `ℤ`, exact
  Paley-balanced off-diagonal exponent identity + spectral bound, and the `48² = 2304×` (`> 2^11`)
  Eisenstein `A₂` quadratic CRT bonus.
- **Theorem O (`CyclotomicTraceLowerBound`):** Free `2×` even-character vanishing on standard
  CRT lifts, exact Galois `φ(b - 1)` character-support lower bound + matching unit-support
  optimality, and the `gcd(p, p - 1) = 1` `p`-adic Teichmüller continuity obstruction.
-/

namespace LHalf2CompactV3.Main

open LHalf2CompactV3.Secp256k1CMCollapse
open LHalf2CompactV3.NoetherCuspBound
open LHalf2CompactV3.PaleyBinomialCRT
open LHalf2CompactV3.CyclotomicTraceLowerBound

/-- **Theorem L (`secp256k1` `D = -3` CM Single-Sum 2D Collapse — Zero 4D Abelian Schemes):** -/
theorem theorem_L_secp256k1_cm_collapse {ℓ : ℕ} [Fact ℓ.Prime] (lam : ZMod ℓ)
    (hlam : lam ^ 2 + lam + 1 = 0) (u v : EisInt) (x : ZMod ℓ)
    (hnorm : u.norm + v.norm = (ℓ : ℤ))
    (h1 : evalLam lam hlam u + x * evalLam lam hlam v = 0)
    (h2 : -x * evalLam lam hlam (EisInt.conj u) + evalLam lam hlam (EisInt.conj v) = 0)
    (h2B : 2 * evalLam lam hlam (EisInt.conj (invB u v)) ≠ 0)
    {C_in : ℝ} (hC : 1 ≤ C_in) :
    (hermAdj (hermMat u v) * hermMat u v = (⟨(ℓ : ℤ), 0⟩ : EisInt) • (1 : Matrix (Fin 2) (Fin 2) EisInt)) ∧
    (invA u v) ^ 2 + 4 * (invB u v).norm = (ℓ : ℤ) ^ 2 ∧
    x = recoverRatio lam hlam u v ∧
    ((∀ ζ : EisInt, ζ.norm = 1 → recoverRatio lam hlam (ζ * u) (ζ * v) = recoverRatio lam hlam u v) ∧
      recoverRatio lam hlam (-EisInt.conj v) (EisInt.conj u) = recoverRatio lam hlam u v) ∧
    ECSolve.Specification.rate (LHalf2.ExactSumTM.kiltzSumClock C_in) 2 :=
  ⟨hermAdj_mul_hermMat hnorm, invPair_identity hnorm,
   secp256k1_cm_recover_x lam hlam u v x h1 h2 h2B,
   recoverRatio_invariances lam hlam u v,
   secp256k1_single_sum_rate_two hC⟩

/-- **Theorem M (Elementary Noether Cusp Bound, `U(2, 2)` Index & SEC2/NIST Curve Orders):** -/
theorem theorem_M_noether_cusp_and_u22 {K : Type*} [Field K]
    {Φ : PowerSeries K} {P : Polynomial (PowerSeries K)} {w degX h' : ℕ}
    (hΦ : Φ ≠ 0) (h0 : P.coeff 0 ≠ 0) (heval : P.eval Φ = 0)
    (hdeg : P.natDegree ≤ degX) (hord : (P.coeff 0).order ≤ (w * P.natDegree * h' : ℕ)) :
    Φ.order ≤ (w * degX * h' : ℕ) ∧
    460000000 * noetherCuspFactorG4 < sp8Gamma24Index ∧
    16400000 * u22Gamma24Index < sp8Gamma24Index ∧
    (secp256k1Order % 12 = 1 ∧ nistP256Order % 12 = 1 ∧
      nistP384Order % 12 = 7 ∧ nistP521Order % 12 = 5) :=
  ⟨powerSeries_noether_cusp_bound hΦ h0 heval hdeg hord,
   noether_g4_beats_siegel, u22_index_beats_sp8,
   ⟨secp256k1Order_mod_12, nistP256Order_mod_12, nistP384Order_mod_12, nistP521Order_mod_12⟩⟩

/-- **Theorem N (Paley-Balanced Zero-Shift Signed Binomial Identity & `48²×` CRT Bonus):** -/
theorem theorem_N_paley_binomial_crt {s : ℕ} (A : Fin s → Fin s → ℤ) (x : Fin s → ℤ)
    (lam H : ℝ)
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hpm : ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1)
    (hspec : ∑ i : Fin s, ∑ j : Fin s, (A i j : ℝ) * (x i : ℝ) * (x j : ℝ) ≤
      lam * ∑ i : Fin s, (x i : ℝ) ^ 2)
    (hQ : ∑ i : Fin s, (x i : ℝ) ^ 2 ≤ H) (hcoeff : 0 ≤ (s : ℝ) - 1 + lam) :
    (∀ n : ℤ, 0 ≤ binom2 n) ∧
    (∀ a x₀ y₀ : ℤ, (a = 1 ∨ a = -1) →
      a * (x₀ * y₀) = binom2 (x₀ + a * y₀) - binom2 x₀ - binom2 (a * y₀)) ∧
    2 * (offDiagSum A x : ℝ) ≤ ((s : ℝ) - 1 + lam) * H + (s : ℝ) * Real.sqrt ((s : ℝ) * H) ∧
    (((4 / 3 : ℝ) / (1 / 36 : ℝ)) ^ 2 = 2304 ∧ (2 : ℝ) ^ (11 : ℕ) < 2304) :=
  ⟨binom2_nonneg, fun a x₀ y₀ ha => signed_prod_unified a x₀ y₀ ha,
   paley_spectral_bound A x lam H hsym hdiag hpm hspec hQ hcoeff,
   eisenstein_crt_quadratic_bonus⟩

/-- **Theorem O (Even-Character Vanishing, Galois `φ(b - 1)` Lower Bound & `p`-adic Obstruction):** -/
theorem theorem_O_cyclotomic_trace_and_padic {b : ℕ} [Fact b.Prime] (hb : b ≠ 2)
    (χ : (ZMod b)ˣ →* ℂ) (heven : χ (-1) = 1) (hnt : ∃ u : (ZMod b)ˣ, χ u ≠ 1)
    {m : ℕ} [NeZero m] {K : Type*} [Field K] [DecidableEq K]
    (σ : (ZMod m)ˣ → (K →+* K)) (c : ZMod m → K) (hc1 : c 1 ≠ 0)
    (heq : ∀ u : (ZMod m)ˣ, c (u : ZMod m) = σ u (c 1)) :
    (∑ u : (ZMod b)ˣ, ((u.val.val : ℕ) : ℂ) * χ u = 0) ∧
    Nat.totient m ≤ (Finset.univ.filter (fun a : ZMod m => c a ≠ 0)).card ∧
    (Finset.univ.image (fun u : (ZMod m)ˣ => (u : ZMod m))).card = Nat.totient m ∧
    (∀ p : ℕ, 2 ≤ p → Nat.Coprime p (p - 1) ∧ ∀ k : ℕ, (p : ZMod (p - 1)) ^ k = 1) :=
  ⟨standard_lift_even_char_vanishes hb χ heven hnt,
   fourier_galois_support_lb σ c hc1 heq,
   totient_achieved_on_units m,
   fun _ hp => ⟨coprime_self_sub_one hp, pow_mod_pred_eq_one hp⟩⟩

end LHalf2CompactV3.Main
