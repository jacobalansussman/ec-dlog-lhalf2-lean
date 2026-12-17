import LHalf2.RateTwo
import LHalf2.HyperplaneRecovery
import LHalf2.PrimeOrderReduce

/-!
# Problem Specifications & Minimal Fourfold Abelian-Scheme Interface (Kiltz 2612.03048v1)
Single-tape `TM0` specs (Theorem 1.1 & Corollary 1.2), auditable algebraic-geometry bridge
(`ProbeZeroSet`, `FourfoldSumBridge`), hyperplane/CRT recovery proofs, and `L[1/2, 2]` transfers.
-/

namespace LHalf2.AbelianInterface

open scoped Matrix
open ECSolve.Primary ECSolve.Specification LHalf2 LHalf2.RateTwo LHalf2.PrimeOrderReduce

/-! ## 1. Problem Specifications (Theorem 1.1 & Corollary 1.2) -/

/-- Prime-order elliptic-curve discrete log input with `log₂ q ≤ (log₂ ℓ)^deg` (Theorem 1.1). -/
structure PrimeOrderCurveInput (deg : ℕ) where
  curve : CurveInput
  ℓ : ℕ
  hPrime : ℓ.Prime
  hOrd : addOrderOf curve.P = ℓ
  hMem : ∃ x : ℕ, x • curve.P = curve.Q
  hPoly : Nat.clog 2 curve.q ≤ (Nat.clog 2 ℓ) ^ deg

/-- Binary tape encoding of a prime-order instance `(E, P, Q, ℓ)`. -/
def primeOrderInput {deg : ℕ} (D : PrimeOrderCurveInput deg) : Bits :=
  pair (input D.curve) (number D.ℓ)

/-- Curve input with a prime factorization `factors` of `N = factors.prod ≤ 4 q` killing `P`. -/
structure FactoredOrderCurveInput where
  curve : CurveInput
  factors : List ℕ
  hPrime : ∀ p ∈ factors, p.Prime
  hKill : factors.prod • curve.P = 0
  hBound : factors.prod ≤ 4 * curve.q

lemma FactoredOrderCurveInput.prod_pos (D : FactoredOrderCurveInput) : 0 < D.factors.prod :=
  Nat.pos_of_ne_zero (List.prod_ne_zero fun h0 => (D.hPrime 0 h0).ne_zero rfl)

def natListBits : List ℕ → Bits
  | [] => number 0
  | n :: ns => pair (number n) (natListBits ns)

/-- Binary tape encoding of a factored-order instance `(E, P, Q, factors)`. -/
def factoredOrderInput (D : FactoredOrderCurveInput) : Bits :=
  pair (input D.curve) (natListBits D.factors)

/-- Single-tape `TM0` deterministic `L_ℓ[1/2, c]` prime-order discrete-log complexity. -/
def PrimeOrderAt (c : ℝ) (deg : ℕ) : Prop :=
  ∃ a s : ℕ, ∃ M : Turing.TM0.Machine (Fin (a + 3)) (Fin (s + 1)), ∃ t : ℕ → ℕ,
    rate t c ∧ ∀ D : PrimeOrderCurveInput deg, ∃ x : ℕ,
      correct D.curve (some x) ∧ halts M (primeOrderInput D) (output (some x)) (t D.ℓ)

/-- Single-tape `TM0` deterministic `L_q[1/2, c]` factored-order discrete-log complexity. -/
def FactoredOrderAt (c : ℝ) : Prop :=
  ∃ a s : ℕ, ∃ M : Turing.TM0.Machine (Fin (a + 3)) (Fin (s + 1)), ∃ t : ℕ → ℕ,
    rate t c ∧ ∀ D : FactoredOrderCurveInput, ∃ r : ℕ, ∃ z : Option ℕ,
      correctPair D.curve r z ∧
      halts M (factoredOrderInput D) (pair (number r) (output z)) (t D.curve.q)

/-- Bridges `PrimeOrderReduce.extractOrder` and `pohligHellmanFull` to `correctPair`. -/
theorem factoredOrder_pohligHellman_correctPair (D : FactoredOrderCurveInput)
    [DecidableEq D.curve.W.Point] (solvePrime : ℕ → D.curve.W.Point → D.curve.W.Point → Option ℕ)
    (pps : List (ℕ × ℕ)) (hprime : ∀ pa ∈ pps, pa.1.Prime ∧ 0 < pa.2)
    (hnodup : (pps.map Prod.fst).Nodup)
    (hprod : (pps.map fun pa => pa.1 ^ pa.2).prod = extractOrder D.curve.P D.factors.prod D.factors)
    (horacle : ∀ pa ∈ pps, PrimeOracleSpec (solvePrime pa.1) pa.1
      (((pps.map fun pa => pa.1 ^ pa.2).prod / pa.1) • D.curve.P)) :
    correctPair D.curve (extractOrder D.curve.P D.factors.prod D.factors)
      (pohligHellmanFull solvePrime pps D.curve.P D.curve.Q) := by
  have hext : extractOrder D.curve.P D.factors.prod D.factors = addOrderOf D.curve.P :=
    extractOrder_eq_addOrderOf D.curve.P D.factors.prod D.factors D.prod_pos D.hKill D.hPrime rfl
  have hord_pos : 0 < addOrderOf D.curve.P :=
    Nat.pos_of_dvd_of_pos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr D.hKill) D.prod_pos
  have hleast : IsLeast {m : ℕ | 0 < m ∧ m • D.curve.P = 0} (addOrderOf D.curve.P) :=
    ⟨⟨hord_pos, addOrderOf_nsmul_eq_zero D.curve.P⟩, fun m ⟨hm_pos, hm0⟩ =>
      Nat.le_of_dvd hm_pos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm0)⟩
  have hph := pohligHellmanFull_spec solvePrime pps D.curve.P D.curve.Q hprime hnodup
    (hext.symm.trans hprod.symm) horacle
  refine ⟨hext ▸ hleast, ?_⟩
  cases hres : pohligHellmanFull solvePrime pps D.curve.P D.curve.Q with
  | none =>
    rw [hres] at hph
    exact ⟨⟨fun _ ⟨j, hj⟩ => hph j hj, fun _ => rfl⟩,
      fun j => ⟨fun h => (nomatch h), fun ⟨hj, _⟩ => (hph j hj).elim⟩⟩
  | some x =>
    rw [hres] at hph; rcases hph with ⟨_, hx_eq, hx_min⟩
    refine ⟨⟨fun h => (nomatch h), fun h => (h ⟨x, hx_eq⟩).elim⟩, fun j => ⟨?_, ?_⟩⟩
    · intro h; cases h; exact ⟨hx_eq, hx_min⟩
    · rintro ⟨hj_eq, hj_min⟩; exact congrArg some (le_antisymm (hx_min j hj_eq) (hj_min x hx_eq))

/-! ## 2. Minimal Algebraic-Geometry Interface (`ProbeZeroSet` & `FourfoldSumBridge`) -/

/-- Deterministic theta-sum zero-set probe oracle on `𝔽_r^4` for a Minkowski orthogonal basis `M`
of `Λ_x` (Kiltz Proposition 17.1 Eq. 17.3 & Theorem 19.1 Eq. 19.3). -/
structure ProbeZeroSet {deg : ℕ} (D : PrimeOrderCurveInput deg)
    (a₀ b₀ x : ZMod D.ℓ) (M : Matrix (Fin 4) (Fin 4) ℤ) (r : ℕ) where
  hℓ3 : 3 < D.ℓ
  hℓp : D.ℓ ≠ D.curve.p
  hab : a₀ ^ 2 + b₀ ^ 2 = -1
  hx : x.val • D.curve.P = D.curve.Q
  hMMt : M * Mᵀ = (D.ℓ : ℤ) • 1
  hker : ∀ z : Fin 4 → ZMod D.ℓ,
    (M.map (Int.cast : ℤ → ZMod D.ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x
  hrPrime : r.Prime
  hr4 : 4 < r
  hrp : r ≠ D.curve.p
  hrℓ : r ≠ D.ℓ
  probeZero : (Fin 4 → ZMod r) → Bool
  zero_iff : ∀ z : Fin 4 → ZMod r,
    probeZero z = true ↔ z ∈ zeroUnion (M.map (Int.cast : ℤ → ZMod r))

/-- Auditable algebraic-geometry & single-tape `TM0` realization bridge isolating Kiltz
Sections 4–5, 7, 11, 17–19, 23.3–23.5 (Theorem 3.2 + Theorem 19.1 + Pohlig–Hellman driver). -/
structure FourfoldSumBridge (deg : ℕ) where
  mkProbe :
    ∀ (D : PrimeOrderCurveInput deg), 3 < D.ℓ → D.ℓ ≠ D.curve.p →
    ∀ (a₀ b₀ x : ZMod D.ℓ), a₀ ^ 2 + b₀ ^ 2 = -1 → x.val • D.curve.P = D.curve.Q →
    ∀ (M : Matrix (Fin 4) (Fin 4) ℤ), M * Mᵀ = (D.ℓ : ℤ) • 1 →
      (∀ z : Fin 4 → ZMod D.ℓ,
        (M.map (Int.cast : ℤ → ZMod D.ℓ)).mulVec z = 0 ↔ z ∈ planeV a₀ b₀ x) →
    ∀ (r : ℕ), r.Prime → 4 < r → r ≠ D.curve.p → r ≠ D.ℓ →
    ProbeZeroSet D a₀ b₀ x M r
  aPrime : ℕ
  sPrime : ℕ
  primeMachine : Turing.TM0.Machine (Fin (aPrime + 3)) (Fin (sPrime + 1))
  primeTime : ℕ → ℕ
  CPrime : ℝ
  primeCost : ∀ᶠ ℓ in Filter.atTop, (primeTime ℓ : ℝ) ≤ totalTwo CPrime (ECIdentity.Rate.bits ℓ)
  primeHalts : ∀ D : PrimeOrderCurveInput deg, ∃ x : ℕ,
    correct D.curve (some x) ∧ halts primeMachine (primeOrderInput D) (output (some x)) (primeTime D.ℓ)
  aFactored : ℕ
  sFactored : ℕ
  factoredMachine : Turing.TM0.Machine (Fin (aFactored + 3)) (Fin (sFactored + 1))
  factoredTime : ℕ → ℕ
  CFactored : ℝ
  factoredCost : ∀ᶠ q in Filter.atTop, (factoredTime q : ℝ) ≤ totalTwo CFactored (ECIdentity.Rate.bits q)
  factoredHalts : ∀ D : FactoredOrderCurveInput, ∃ r : ℕ, ∃ z : Option ℕ,
    correctPair D.curve r z ∧
    halts factoredMachine (factoredOrderInput D) (pair (number r) (output z)) (factoredTime D.curve.q)

/-! ## 3. Proved Structural Recovery & `L[1/2, 2]` Rate Theorems -/

/-- Nonzero hyperplane normals whose hyperplanes lie inside `{z | probeZero z = true}`. -/
noncomputable def probeNormals {deg : ℕ} {D : PrimeOrderCurveInput deg} {a₀ b₀ x : ZMod D.ℓ}
    {M : Matrix (Fin 4) (Fin 4) ℤ} {r : ℕ} (P : ProbeZeroSet D a₀ b₀ x M r) : Finset (Fin 4 → ZMod r) :=
  letI : NeZero r := ⟨P.hrPrime.ne_zero⟩
  Finset.univ.filter fun w => w ≠ 0 ∧ ∀ z : Fin 4 → ZMod r, w ⬝ᵥ z = 0 → P.probeZero z = true

/-- Projectively invariant squared linear form `(ℓ / (w · w)) * (w · z)^2` over `𝔽_r`. -/
def recoveredSqForm (ℓ r : ℕ) (w z : Fin 4 → ZMod r) : ZMod r :=
  (ℓ : ZMod r) * (w ⬝ᵥ z) ^ 2 * (w ⬝ᵥ w)⁻¹

/-- Finite set of squared linear forms recovered from hyperplanes inside `probeZero`. -/
noncomputable def probeSqForms {deg : ℕ} {D : PrimeOrderCurveInput deg} {a₀ b₀ x : ZMod D.ℓ}
    {M : Matrix (Fin 4) (Fin 4) ℤ} {r : ℕ} (P : ProbeZeroSet D a₀ b₀ x M r) : Finset ((Fin 4 → ZMod r) → ZMod r) := by
  classical exact (probeNormals P).image (recoveredSqForm D.ℓ r)

/-- Univariate invariant polynomial `∏ f ∈ probeSqForms P, (Y - f(z))` reconstructed from `P`. -/
noncomputable def probeInvPolyF {deg : ℕ} {D : PrimeOrderCurveInput deg} {a₀ b₀ x : ZMod D.ℓ}
    {M : Matrix (Fin 4) (Fin 4) ℤ} {r : ℕ} (P : ProbeZeroSet D a₀ b₀ x M r) (z : Fin 4 → ZMod r) :
    Polynomial (ZMod r) :=
  ∏ f ∈ probeSqForms P, (Polynomial.X - Polynomial.C (f z))

/-- Enumerating hyperplanes inside `{z | P.probeZero z = true}` uniquely recovers the exact
multiset of squared linear forms `((M mod r)_i · z)^2` and reconstructs `invPolyF M z` mod `r`. -/
theorem probeZero_recovers_squared_forms {deg : ℕ} {D : PrimeOrderCurveInput deg}
    {a₀ b₀ x : ZMod D.ℓ} {M : Matrix (Fin 4) (Fin 4) ℤ} {r : ℕ}
    (P : ProbeZeroSet D a₀ b₀ x M r) :
    (probeSqForms P).val =
      (Finset.univ : Finset (Fin 4)).val.map
        (fun i z => ((M.map (Int.cast : ℤ → ZMod r)) i ⬝ᵥ z) ^ 2) ∧
    ∀ z : Fin 4 → ZMod r, probeInvPolyF P z = invPolyF M z := by
  classical
  haveI : Fact r.Prime := ⟨P.hrPrime⟩; haveI : Fact D.ℓ.Prime := ⟨D.hPrime⟩
  haveI : NeZero r := ⟨P.hrPrime.ne_zero⟩
  set Mr := M.map (Int.cast : ℤ → ZMod r)
  set g : Fin 4 → ((Fin 4 → ZMod r) → ZMod r) := fun i z => (Mr i ⬝ᵥ z) ^ 2
  have hℓr : (D.ℓ : ZMod r) ≠ 0 := natCast_ne_zero_of_ne_prime P.hrℓ
  have hMr := matrix_mul_transpose_zmod (r := r) P.hMMt
  have hg_inj : Function.Injective g := fun i j hij => by
    by_contra hne
    have hval := congrFun hij (Mr j)
    have hdot_ij : Mr i ⬝ᵥ Mr j = 0 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, hne] using congrFun (congrFun hMr i) j
    have hdot_jj : Mr j ⬝ᵥ Mr j = (D.ℓ : ZMod r) := row_dot_self_zmod (r := r) P.hMMt j
    simp only [g, hdot_ij, hdot_jj, zero_pow (by decide : 2 ≠ 0)] at hval
    exact pow_ne_zero 2 hℓr hval.symm
  have hset : probeSqForms P = Finset.univ.image g := by
    ext f
    simp only [probeSqForms, probeNormals, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨w, ⟨hw0, hwsub⟩, rfl⟩
      obtain ⟨i, c, hc, hwc⟩ := hyperplane_in_union_four P.hr4 P.hrℓ P.hMMt hw0
        (fun z hz => (P.zero_iff z).mp (hwsub z hz))
      exact ⟨i, funext fun z => ((projective_normal_sq_form P.hrℓ P.hMMt hc hwc).2.2 z).symm⟩
    · rintro ⟨i, rfl⟩
      have hri0 : Mr i ≠ 0 := fun h0 => by
        have h : Mr i ⬝ᵥ Mr i = (D.ℓ : ZMod r) := row_dot_self_zmod (r := r) P.hMMt i
        rw [h0, zero_dotProduct] at h; exact hℓr h.symm
      refine ⟨Mr i, ⟨hri0, fun z hz => (P.zero_iff z).mpr ⟨i, hz⟩⟩, ?_⟩
      exact funext (projective_normal_sq_form P.hrℓ P.hMMt one_ne_zero (one_smul _ _).symm).2.2
  refine ⟨by rw [hset, Finset.image_val_of_injOn hg_inj.injOn], fun z => ?_⟩
  rw [probeInvPolyF, hset, Finset.prod_image (fun _ _ _ _ h => hg_inj h)]
  exact Finset.prod_congr rfl fun i _ => by simp [g, Mr, dotProduct]

/-- Given `ProbeZeroSet` probes over a finite prime set `R` with `∏ r ∈ R, r > 2(1 + 4ℓ)^4`,
`invPolyF M` is uniquely determined over `ℤ` and `recoverGcd x s = X - C x` recovers `x`. -/
theorem probeZero_set_recovers_x {deg : ℕ} {D : PrimeOrderCurveInput deg} {a₀ b₀ x : ZMod D.ℓ}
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
    recoverGcd x s = Polynomial.X - Polynomial.C x := by
  haveI : Fact D.ℓ.Prime := ⟨D.hPrime⟩
  have hne : R.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.prod_empty] at hprod
    have : 1 ≤ (1 + 4 * D.ℓ) ^ 4 := one_le_pow₀ (by omega); omega
  obtain ⟨r₀, hr₀⟩ := hne; have P₀ := probes r₀ hr₀
  have hodd : D.ℓ ≠ 2 := by have := P₀.hℓ3; omega
  have hprimeR : ∀ r ∈ R, r.Prime := fun r hr => (probes r hr).hrPrime
  have hrec := recover_x_unique hodd P₀.hab x P₀.hker
  refine ⟨?_, ?_, fun X₀ => invPolyF_uVec_eq_X_pow_four_iff hodd P₀.hab x X₀ P₀.hker, hrec.1, hrec.2⟩
  · exact fun z hz M' hM' hmod => invPolyF_crt_unique hM' P₀.hMMt hz hprimeR hprod fun r hr =>
      (hmod r hr).trans ((probeZero_recovers_squared_forms (probes r hr)).2 _)
  · intro z hz F hF hmod
    refine polyF_crt_unique hF (fun k => by push_cast; exact invPolyF_coeff_abs_le P₀.hMMt hz k)
      hprimeR hprod fun r hr => ?_
    rw [invPolyF_map, hmod r hr]; exact (probeZero_recovers_squared_forms (probes r hr)).2 _

/-- Any `FourfoldSumBridge deg` yields `PrimeOrderAt 2 deg` via `rate_two_of_overhead_work`. -/
theorem primeOrderAt_two_of_bridge {deg : ℕ} (B : FourfoldSumBridge deg) : PrimeOrderAt 2 deg := by
  obtain ⟨hle, hrate⟩ := rate_two_of_overhead_work B.primeCost
  refine ⟨B.aPrime, B.sPrime, B.primeMachine, clockTwo B.primeTime, hrate, fun D => ?_⟩
  obtain ⟨x, hcorr, j, hj, q, hrun, hhalt⟩ := B.primeHalts D
  exact ⟨x, hcorr, j, hj.trans (hle D.ℓ), q, hrun, hhalt⟩

/-- Any `FourfoldSumBridge deg` yields `FactoredOrderAt 2` via `rate_two_of_overhead_work`. -/
theorem factoredOrderAt_two_of_bridge {deg : ℕ} (B : FourfoldSumBridge deg) : FactoredOrderAt 2 := by
  obtain ⟨hle, hrate⟩ := rate_two_of_overhead_work B.factoredCost
  refine ⟨B.aFactored, B.sFactored, B.factoredMachine, clockTwo B.factoredTime, hrate, fun D => ?_⟩
  obtain ⟨r, z, hcorr, j, hj, q, hrun, hhalt⟩ := B.factoredHalts D
  exact ⟨r, z, hcorr, j, hj.trans (hle D.curve.q), q, hrun, hhalt⟩

end LHalf2.AbelianInterface
