import LHalf2.ExactSumTM
import LHalf2.CommonDenomDouble
import LHalf2.MonicTraceSelect
import LHalf2.FourFactorNet
import LHalf2.ThetaUniformization_P2
import LHalf2.AbelianInterface

/-!
# Top-Level `L[1/2, 2]` Formalization (`LHalf2.Theorem11`)

Assembles all five tracks of our Lean 4 (`v4.30.0-rc2`) formalization of Eike Kiltz's
*"Elliptic Curve Discrete Logarithms in L[1/2, 2] Time"* (`hexagon:2612.03048v1`):

- **Track A (Unconditional, Section 2 / Lemma 2.1):**
  - `lemma_2_1_rate_two`: unconditional `ECSolve.Specification.rate (kiltzSumClock C_in) 2`
    dominating the concrete single-tape Mathlib `TM0` step count `totalBoxTM0Steps`.
  - `lemma_2_1_exact_sum_tm0`: unconditional exactness + `L[1/2, 2]` single-tape `TM0`
    step bound (`≤ overheadTwo _ n * nodeTimeTwo n`) + `2^{O(√n)}` peak space bound.
- **Track B (Unconditional, Sections 16, 21, 23.1):**
  - `lemma_16_1_minkowski_basis`: unconditional existence of `M : Matrix (Fin 4) (Fin 4) ℤ`
    with `Mᵀ * M = M * Mᵀ = ℓ • 1` and `ker(M mod ℓ) = row(M mod ℓ) = planeV a₀ b₀ X`.
  - `section_21_probe_recovers_x`: unconditional hyperplane detection, row-matching-free
    CRT polynomial uniqueness, and `recoverGcd x s = X - C x`.
- **Track C (Unconditional, Sections 6, 8, 9, 18.3, 23.2):**
  - `prop_6_1_common_denom_doubling`: common-denominator doubling `P_doub h w = D^{e_h} • F w`.
  - `lemma_8_1_monic_trace_select`: characteristic-free monic algebra trace selection.
  - `lemma_23_1_four_factor_root_free`: root-free four-factor elliptic-net cancellation.
- **Track D (Unconditional, Section 20):**
  - `section_20_theta_factorization`: complex 4D odd theta double-sum factorization into
    `ℓ^2 * signM M * ∏ i, oddTheta1 (ℓ τ) (ℓ (M Z)_i)`.
  - `section_20_theta_vanishes_on_lattice`: vanishing whenever `(M Z)_i ∈ (1/ℓ)ℤ + τℤ`.
- **Track E (Section 22 + End-to-End Theorem 1.1 & Corollary 1.2):**
  - `section_22_factored_order_correctPair`: unconditional Pohlig–Hellman + CRT reduction.
  - `theorem_1_1_prime_order_LHalf2`: deterministic single-tape `TM0` `L_ℓ[1/2, 2]` prime-order
    ECDLP (`PrimeOrderAt 2 deg`), parameterized cleanly over `FourfoldSumBridge deg` (zero axioms).
  - `corollary_1_2_factored_order_LHalf2`: deterministic single-tape `TM0` `L_q[1/2, 2]` general
    factored-order ECDLP (`FactoredOrderAt 2`), parameterized cleanly over `FourfoldSumBridge deg`.
-/

namespace LHalf2.Theorem11

open Finset BigOperators Polynomial
open scoped Matrix
open ECIdentity.Rate
open LHalf2 LHalf2.RateTwo LHalf2.BoxPartition LHalf2.SingleLevelLayout LHalf2.ExactSumTM
open LHalf2.CommonDenomDouble LHalf2.MonicTraceSelect LHalf2.FourFactorNet
open LHalf2.ThetaUniformization LHalf2.PrimeOrderReduce LHalf2.AbelianInterface

/-! ## Track A: Unconditional Section 2 / Lemma 2.1 Single-Tape `TM0` `L[1/2, 2]` Engine -/

/-- Unconditional `L[1/2, 2]` rate theorem for Kiltz Lemma 2.1's concrete single-tape `TM0` clock. -/
theorem lemma_2_1_rate_two {C_in : ℝ} (hC : 15 ≤ C_in) :
    ECSolve.Specification.rate (kiltzSumClock C_in) 2 ∧
    ∀ {q ℓ p e m : ℕ} {fRem : List ℕ} {bases : List Sqrt12.NodeTypes.BaseTermData}
      {totalExpBound : ℕ},
      16 ≤ bits q →
      KiltzIntervalBudget (bits q) ℓ C_in p e m fRem bases totalExpBound →
      totalBoxTM0Steps (bits q) ℓ p e m fRem bases totalExpBound ≤ kiltzSumClock C_in q :=
  ExactSumTM.lemma_2_1_rate_two hC

/-- Unconditional single-tape `TM0` exactness, `L[1/2, 2]` time, and `2^{O(√n)}` space for Lemma 2.1. -/
theorem lemma_2_1_exact_sum_tm0 :
    ∃ a s : ℕ, ∃ M : Turing.TM0.Machine (Fin (a + 3)) (Fin (s + 1)),
      ∀ {n ℓ p e m : ℕ} {C_in : ℝ} {fRem : List ℕ} {bases : List Sqrt12.NodeTypes.BaseTermData}
        {totalExpBound : ℕ},
        16 ≤ n →
        KiltzIntervalBudget n ℓ C_in p e m fRem bases totalExpBound →
        (∀ inp ∈ boxInputs n ℓ p e m fRem bases totalExpBound,
          ECSolve.Specification.halts M
            (ECSolve.TraceCRT.BinaryPT.Tree.bits (ECSolve.TraceCRT.BinaryPT.encode inp))
            (ECSolve.TraceCRT.BinaryPT.Tree.bits
              (ECSolve.TraceCRT.BinaryPT.encode (Sqrt12.NodeTypes.nodeTargetRem inp)))
            (singleBoxTM0Steps inp)) ∧
        (totalBoxTM0Steps n ℓ p e m fRem bases totalExpBound : ℝ) ≤
          overheadTwo (innerTM0TimeConst C_in + 4) n * nodeTimeTwo n ∧
        (peakBoxSpace n ℓ p e m fRem bases totalExpBound : ℝ) ≤
          overheadTwo (innerSpaceConst C_in) n :=
  ExactSumTM.kiltz_boxes_tm0_total_time_and_space

/-! ## Track B: Unconditional Lemma 16.1 (Minkowski) & Section 21 (Hyperplane/CRT/GCD Recovery) -/

/-- Unconditional Lemma 16.1: existence of `M : Matrix (Fin 4) (Fin 4) ℤ` with
`Mᵀ * M = M * Mᵀ = ℓ • 1` and `ker(M mod ℓ) = row(M mod ℓ) = planeV a₀ b₀ X`. -/
theorem lemma_16_1_minkowski_basis {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (X : ZMod ℓ) :
    ∃ M : Matrix (Fin 4) (Fin 4) ℤ,
      Mᵀ * M = (ℓ : ℤ) • 1 ∧
      M * Mᵀ = (ℓ : ℤ) • 1 ∧
      (∀ i : Fin 4, (fun j => (M i j : ZMod ℓ)) ∈ planeV a₀ b₀ X) ∧
      (∀ z : Fin 4 → ZMod ℓ,
        (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ X) :=
  LHalf2.minkowski_orthogonal_basis hodd hab X

/-- Unconditional Section 21: `ProbeZeroSet` probes over primes with `∏ r > 2(1+4ℓ)^4`
uniquely determine `invPolyF M` over `ℤ` and extract `x` via `recoverGcd x s = X - C x`. -/
theorem section_21_probe_recovers_x {deg : ℕ} {D : PrimeOrderCurveInput deg} {a₀ b₀ x : ZMod D.ℓ}
    {M : Matrix (Fin 4) (Fin 4) ℤ} {R : Finset ℕ} (hprod : 2 * (1 + 4 * D.ℓ) ^ 4 < ∏ r ∈ R, r)
    (probes : ∀ r ∈ R, ProbeZeroSet D a₀ b₀ x M r) :
    haveI : Fact D.ℓ.Prime := ⟨D.hPrime⟩
    let s := (M.map (Int.cast : ℤ → ZMod D.ℓ)).mulVec (d₂ a₀ b₀)
    (∀ (z : Fin 4 → ℤ), (∀ j : Fin 4, |z j| ≤ 1) →
      ∀ (M' : Matrix (Fin 4) (Fin 4) ℤ), M' * M'ᵀ = (D.ℓ : ℤ) • 1 →
      (∀ r (hr : r ∈ R), invPolyF M' (fun j => (z j : ZMod r)) =
        probeInvPolyF (probes r hr) (fun j => (z j : ZMod r))) → invPolyF M' z = invPolyF M z) ∧
    (∀ (z : Fin 4 → ℤ), (∀ j : Fin 4, |z j| ≤ 1) →
      ∀ (F : Polynomial ℤ), (∀ k, |F.coeff k| ≤ ((1 + 4 * D.ℓ) ^ 4 : ℕ)) →
      (∀ r (hr : r ∈ R), F.map (Int.castRingHom (ZMod r)) =
        probeInvPolyF (probes r hr) (fun j => (z j : ZMod r))) → F = invPolyF M z) ∧
    (∀ X₀ : ZMod D.ℓ, invPolyF M (uVec a₀ b₀ X₀) = Polynomial.X ^ 4 ↔ X₀ = x) ∧
    (∀ X₀ : ZMod D.ℓ, (∀ k : Fin 4, (F_u_coeff x s k).eval X₀ = 0) ↔ X₀ = x) ∧
    recoverGcd x s = Polynomial.X - Polynomial.C x :=
  AbelianInterface.probeZero_set_recovers_x hprod probes

/-! ## Track C: Unconditional Prop 6.1, Lemma 8.1, & Lemma 23.1 -/

/-- Unconditional Proposition 6.1: common-denominator doubling `P_doub h w = D^{e_h} • F w`. -/
theorem prop_6_1_common_denom_doubling {R : Type*} [CommRing R] {Vec : Type*}
    [AddCommGroup Vec] [Module R Vec] {s : ℕ}
    (stepAdd : Vec → Vec → (Fin s → Bool) → Vec)
    (F : (Fin s → ℕ) → Vec) (P₀ : (Fin s → Bool) → Vec) (d ωP : (Fin s → Bool) → R)
    (hScale : ∀ (c : R) (u v : Vec) (ϵ : Fin s → Bool),
      stepAdd (c • u) (c • v) ϵ = c ^ 4 • stepAdd u v ϵ)
    (hStep : ∀ (z : Fin s → ℕ) (ϵ : Fin s → Bool),
      stepAdd (F (z + boolToNat ϵ)) (F z) ϵ = ωP ϵ • F (2 • z + boolToNat ϵ))
    (hParity : ∀ ϵ : Fin s → Bool, P₀ ϵ = d ϵ • F (boolToNat ϵ)) :
    ∀ (h : ℕ) (w : Fin s → ℕ), (∀ i, w i ≤ 2 ^ h) →
      P_doub stepAdd P₀ d ωP h w = (commonDenom d ωP) ^ (eDoub h) • F w :=
  CommonDenomDouble.P_doub_spec stepAdd F P₀ d ωP hScale hStep hParity

/-- Unconditional Lemma 8.1 (Eq. 8.4): characteristic-free monic algebra trace selection. -/
theorem lemma_8_1_monic_trace_select {R : Type*} [CommRing R] {s : ℕ}
    (f : Fin s → R[X]) (hf : ∀ i, (f i).Monic)
    (a : Fin s → R) (ha : ∀ i, (f i).eval (a i) = 0)
    (G : MvPolynomial (Fin s) R) (Pval : R) (K : ℕ)
    (hG : MvPolynomial.eval a G = Pval * ∏ i : Fin s, (f i).derivative.eval (a i) ^ K) :
    iterTrace f (G * ∏ i : Fin s, embedVar i (dividedDiff (f i) (a i))) =
      Pval * ∏ i : Fin s, (f i).derivative.eval (a i) ^ (K + 1) :=
  MonicTraceSelect.iterTrace_homogenized_eq f hf a ha G Pval K hG

/-- Unconditional Lemma 23.1 (Eq. 23.4): four-factor root-free elliptic-net cancellation. -/
theorem lemma_23_1_four_factor_root_free {R : Type*} [CommRing R] {ℓ : ℕ} (a b : Fin 4 → ℤ)
    (haa : (ℓ : ℤ) ∣ dotProduct a a) (hbb : (ℓ : ℤ) ∣ dotProduct b b)
    (hab : (ℓ : ℤ) ∣ dotProduct a b)
    (γP γQ γPQ ΓP ΓQ ΓPQ δ : Rˣ)
    (hP : ΓP = γP ^ ℓ) (hQ : ΓQ = γQ ^ ℓ) (hPQ : ΓPQ = γPQ ^ ℓ)
    (hδ : δ = γPQ * γP⁻¹ * γQ⁻¹) :
    (∏ i : Fin 4, (γP ^ (a i) ^ 2 * γQ ^ (b i) ^ 2 * δ ^ (a i * b i))) =
      ΓP ^ (dotProduct a a / (ℓ : ℤ)) *
      ΓQ ^ (dotProduct b b / (ℓ : ℤ)) *
      (ΓPQ * ΓP⁻¹ * ΓQ⁻¹) ^ (dotProduct a b / (ℓ : ℤ)) :=
  FourFactorNet.fourFactor_rootFree_eq a b haa hbb hab γP γQ γPQ ΓP ΓQ ΓPQ δ hP hQ hPQ hδ

/-! ## Track D: Unconditional Section 20 Complex 4D Odd Theta Double-Sum Factorization -/

/-- Unconditional Section 20.3: exact fourfold factorization of the plane sum over `ℂ`. -/
theorem section_20_theta_factorization {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (x : ZMod ℓ)
    {u_int v_int : Fin 4 → ℤ}
    (hu : ∀ i, (u_int i : ZMod ℓ) = uVec a₀ b₀ x i)
    (hv : ∀ i, (v_int i : ZMod ℓ) = vVec a₀ b₀ x i)
    {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (hMMt : M * Mᵀ = (ℓ : ℤ) • 1)
    (hrows : ∀ i : Fin 4, (fun j => (M i j : ZMod ℓ)) ∈ planeV a₀ b₀ x)
    (hker : ∀ z : Fin 4 → ZMod ℓ, (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x)
    {τ : ℂ} (hτ : 0 < τ.im) (Z : Fin 4 → ℂ) :
    ∑ j ∈ Finset.range ℓ, ∑ k ∈ Finset.range ℓ,
      ((-1 : ℂ) ^ (∑ i : Fin 4, ((j : ℤ) * u_int i + (k : ℤ) * v_int i))) *
        oddTheta4 τ (fun i => (ℓ : ℂ) * Z i + (((j : ℤ) * u_int i + (k : ℤ) * v_int i : ℤ) : ℂ) / (ℓ : ℂ)) =
    ((ℓ : ℂ) ^ 2) * signM M *
      ∏ i : Fin 4, oddTheta1 ((ℓ : ℂ) * τ) ((ℓ : ℂ) * ∑ j : Fin 4, (M i j : ℂ) * Z j) :=
  ThetaUniformization.plane_sum_oddTheta4_factor hodd hab x hu hv hMtM hMMt hrows hker hτ Z

/-- Unconditional Section 20.3 zero locus: the plane sum vanishes whenever `(M Z)_i ∈ (1/ℓ)ℤ + τℤ`. -/
theorem section_20_theta_vanishes_on_lattice {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {a₀ b₀ : ZMod ℓ} (hab : a₀ ^ 2 + b₀ ^ 2 = -1) (x : ZMod ℓ)
    {u_int v_int : Fin 4 → ℤ}
    (hu : ∀ i, (u_int i : ZMod ℓ) = uVec a₀ b₀ x i)
    (hv : ∀ i, (v_int i : ZMod ℓ) = vVec a₀ b₀ x i)
    {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hMtM : Mᵀ * M = (ℓ : ℤ) • 1) (hMMt : M * Mᵀ = (ℓ : ℤ) • 1)
    (hrows : ∀ i : Fin 4, (fun j => (M i j : ZMod ℓ)) ∈ planeV a₀ b₀ x)
    (hker : ∀ z : Fin 4 → ZMod ℓ, (M.map (Int.cast : ℤ → ZMod ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x)
    {τ : ℂ} (hτ : 0 < τ.im) (Z : Fin 4 → ℂ)
    (hlat : ∃ i : Fin 4, ∃ a b : ℤ,
      (ℓ : ℂ) * (∑ j : Fin 4, (M i j : ℂ) * Z j) = (a : ℂ) + (b : ℂ) * ((ℓ : ℂ) * τ)) :
    ∑ j ∈ Finset.range ℓ, ∑ k ∈ Finset.range ℓ,
      ((-1 : ℂ) ^ (∑ i : Fin 4, ((j : ℤ) * u_int i + (k : ℤ) * v_int i))) *
        oddTheta4 τ (fun i => (ℓ : ℂ) * Z i + (((j : ℤ) * u_int i + (k : ℤ) * v_int i : ℤ) : ℂ) / (ℓ : ℂ)) = 0 :=
  ThetaUniformization.plane_sum_eq_zero_of_M_mulVec_lattice hodd hab x hu hv hMtM hMMt hrows hker hτ Z hlat

/-! ## Track E: Section 22 Reduction & End-to-End Theorem 1.1 / Corollary 1.2 -/

/-- Unconditional Section 22: Pohlig–Hellman + CRT recovers exact `ECSolve.Specification.correctPair`. -/
theorem section_22_factored_order_correctPair (D : FactoredOrderCurveInput)
    [DecidableEq D.curve.W.Point] (solvePrime : ℕ → D.curve.W.Point → D.curve.W.Point → Option ℕ)
    (pps : List (ℕ × ℕ)) (hprime : ∀ pa ∈ pps, pa.1.Prime ∧ 0 < pa.2)
    (hnodup : (pps.map Prod.fst).Nodup)
    (hprod : (pps.map fun pa => pa.1 ^ pa.2).prod = extractOrder D.curve.P D.factors.prod D.factors)
    (horacle : ∀ pa ∈ pps, PrimeOracleSpec (solvePrime pa.1) pa.1
      (((pps.map fun pa => pa.1 ^ pa.2).prod / pa.1) • D.curve.P)) :
    ECSolve.Specification.correctPair D.curve
      (extractOrder D.curve.P D.factors.prod D.factors)
      (pohligHellmanFull solvePrime pps D.curve.P D.curve.Q) :=
  AbelianInterface.factoredOrder_pohligHellman_correctPair D solvePrime pps hprime hnodup hprod horacle

/-- **Theorem 1.1 (Prime order, deterministic single-tape `TM0`, `L_ℓ[1/2, 2]`):**
Parameterized explicitly over `FourfoldSumBridge deg` (zero global axioms). -/
theorem theorem_1_1_prime_order_LHalf2 {deg : ℕ} (B : FourfoldSumBridge deg) :
    PrimeOrderAt 2 deg :=
  AbelianInterface.primeOrderAt_two_of_bridge B

/-- **Corollary 1.2 (Factored order, deterministic single-tape `TM0`, `L_q[1/2, 2]`):**
Parameterized explicitly over `FourfoldSumBridge deg` (zero global axioms). -/
theorem corollary_1_2_factored_order_LHalf2 {deg : ℕ} (B : FourfoldSumBridge deg) :
    FactoredOrderAt 2 :=
  AbelianInterface.factoredOrderAt_two_of_bridge B

end LHalf2.Theorem11
