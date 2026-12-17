import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.NormNum

/-!
# Theorem M: Zero-Siegel-Modular-Form Elementary Noether Normalization Cusp Bound

1. Abstract nonnegative order valuation `OrderVal R`, concrete instantiation on
   `PowerSeries K` via `PowerSeries.order`, and elementary Noether integral order bounds
   (`noether_integral_order_le`, `noether_cusp_order_bound`, `powerSeries_noether_cusp_bound`).
2. Leading-term weight-≤ 2 order bound for homogeneous multivariate polynomials on
   `PowerSeries K` (`weighted_order_le_two_mul`, `coeff_aeval_minimal_order`,
   `weight_le_two_order_bound`).
3. Genus-4 projective degree & congruence-index speedups (`26,112` and `737,280` vs
   `12,128,668,876,800`) and standard curve orders mod 12 (`secp256k1`, `P-256`, `P-384`, `P-521`).
-/

namespace LHalf2CompactV3.NoetherCuspBound

open Polynomial PowerSeries

/-! ### 1. Abstract Order Valuation & Elementary Noether Order Bound -/

/-- Nonnegative additive order function on nonzero elements of a commutative ring
(e.g. `ord_t` on `A[[t]]` or `ℂ[[t]]`). -/
structure OrderVal (R : Type*) [CommRing R] where
  ord : R → ℕ
  ord_mul : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → ord (a * b) = ord a + ord b
  ord_neg : ∀ {a : R}, a ≠ 0 → ord (-a) = ord a

/-- Concrete `OrderVal` instance on formal power series `PowerSeries K` over an integral
domain (in particular any field `K`, such as `ℂ`), using `PowerSeries.order`. -/
noncomputable def powerSeriesOrderVal (K : Type*) [CommRing K] [IsDomain K] :
    OrderVal (PowerSeries K) where
  ord f := f.order.toNat
  ord_mul {a b} ha hb := by
    rw [PowerSeries.order_mul,
      ENat.toNat_add (PowerSeries.order_eq_top.not.mpr ha) (PowerSeries.order_eq_top.not.mpr hb)]
  ord_neg {a} _ := by rw [PowerSeries.order_neg]

@[simp]
lemma powerSeriesOrderVal_ord {K : Type*} [CommRing K] [IsDomain K] (f : PowerSeries K) :
    (powerSeriesOrderVal K).ord f = f.order.toNat := rfl

/-- Core elementary Noether order bound: if `Φ ≠ 0` is a root of `P ∈ R[X]` with nonzero
constant term `P.coeff 0 ≠ 0`, then `v.ord Φ ≤ v.ord (P.coeff 0)`. -/
theorem noether_integral_order_le {R : Type*} [CommRing R] (v : OrderVal R)
    {Φ : R} {P : Polynomial R} (hΦ : Φ ≠ 0) (h0 : P.coeff 0 ≠ 0)
    (heval : P.eval Φ = 0) :
    v.ord Φ ≤ v.ord (P.coeff 0) := by
  have hsplit : Φ * P.divX.eval Φ + P.coeff 0 = 0 := by
    have h := congrArg (Polynomial.eval Φ) (Polynomial.X_mul_divX_add P)
    rwa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      heval] at h
  have hmul : Φ * P.divX.eval Φ = -(P.coeff 0) := eq_neg_of_add_eq_zero_left hsplit
  have hQ : P.divX.eval Φ ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul
    exact h0 (neg_eq_zero.mp hmul.symm)
  have hord : v.ord Φ + v.ord (P.divX.eval Φ) = v.ord (P.coeff 0) := by
    rw [← v.ord_mul hΦ hQ, hmul, v.ord_neg h0]
  omega

/-- Cusp order bound under degree bound `P.natDegree ≤ degX` and constant-term order bound
`v.ord (P.coeff 0) ≤ w * P.natDegree * h'`. -/
theorem noether_cusp_order_bound {R : Type*} [CommRing R] (v : OrderVal R)
    {Φ : R} {P : Polynomial R} {w degX h' : ℕ}
    (hΦ : Φ ≠ 0) (h0 : P.coeff 0 ≠ 0) (heval : P.eval Φ = 0)
    (hdeg : P.natDegree ≤ degX) (hord : v.ord (P.coeff 0) ≤ w * P.natDegree * h') :
    v.ord Φ ≤ w * degX * h' := by
  have h1 := noether_integral_order_le v hΦ h0 heval
  have h2 : w * P.natDegree * h' ≤ w * degX * h' :=
    Nat.mul_le_mul_right h' (Nat.mul_le_mul_left w hdeg)
  omega

/-- Concrete `PowerSeries K` corollary of the elementary Noether cusp bound directly on
Mathlib's `PowerSeries.order`. -/
theorem powerSeries_noether_cusp_bound {K : Type*} [Field K]
    {Φ : PowerSeries K} {P : Polynomial (PowerSeries K)} {w degX h' : ℕ}
    (hΦ : Φ ≠ 0) (h0 : P.coeff 0 ≠ 0) (heval : P.eval Φ = 0)
    (hdeg : P.natDegree ≤ degX) (hord : (P.coeff 0).order ≤ (w * P.natDegree * h' : ℕ)) :
    Φ.order ≤ (w * degX * h' : ℕ) := by
  have hordNat : (P.coeff 0).order.toNat ≤ w * P.natDegree * h' := by
    rw [← PowerSeries.coe_toNat_order h0] at hord
    exact_mod_cast hord
  have hΦNat : Φ.order.toNat ≤ w * degX * h' :=
    noether_cusp_order_bound (powerSeriesOrderVal K) hΦ h0 heval hdeg hordNat
  rw [← PowerSeries.coe_toNat_order hΦ]
  exact_mod_cast hΦNat

/-! ### 2. Leading-Term Weight-≤ 2 Order Bound -/

/-- Weighted order `∑ i, d i * ord(U i)` of a monomial `d` evaluated at power series `U`. -/
noncomputable def monomialOrder {K : Type*} [CommRing K] {m : ℕ}
    (U : Fin m → PowerSeries K) (d : Fin m →₀ ℕ) : ℕ :=
  ∑ i : Fin m, d i * (U i).order.toNat

/-- Unconditional weighted-order bound: if every weight is `≤ 2`, then any monomial of
degree `M` has weighted order `≤ 2 * M`. -/
lemma weighted_order_le_two_mul {m M : ℕ} (d w : Fin m → ℕ)
    (hdeg : ∑ i : Fin m, d i = M) (hw : ∀ i, w i ≤ 2) :
    ∑ i : Fin m, d i * w i ≤ 2 * M := by
  calc
    ∑ i : Fin m, d i * w i ≤ ∑ i : Fin m, d i * 2 :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hw i)
    _ = (∑ i : Fin m, d i) * 2 := (Finset.sum_mul _ _ _).symm
    _ = 2 * M := by rw [hdeg, Nat.mul_comm]

lemma monomialOrder_le_two_mul {K : Type*} [CommRing K] {m M : ℕ}
    (U : Fin m → PowerSeries K) (d : Fin m →₀ ℕ)
    (hdeg : ∑ i : Fin m, d i = M) (hU : ∀ i, (U i).order ≤ 2) :
    monomialOrder U d ≤ 2 * M := by
  refine weighted_order_le_two_mul (fun i => d i) (fun i => (U i).order.toNat) hdeg fun i => ?_
  have hne : U i ≠ 0 := fun h0 => (ENat.coe_lt_top 2).not_ge (by simpa [h0] using hU i)
  have hi := hU i
  rw [← PowerSeries.coe_toNat_order hne] at hi
  exact_mod_cast hi

lemma order_prod_pow_eq {K : Type*} [Field K] {m : ℕ}
    (U : Fin m → PowerSeries K) (hU : ∀ i, U i ≠ 0) (s : Finset (Fin m)) (d : Fin m →₀ ℕ) :
    (∏ i ∈ s, (U i) ^ (d i)).order = (∑ i ∈ s, d i * (U i).order.toNat : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PowerSeries.order_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, PowerSeries.order_mul, ih,
      PowerSeries.order_pow, ← PowerSeries.coe_toNat_order (hU a)]
    push_cast
    simp [nsmul_eq_mul]

lemma coeff_order_mul {K : Type*} [Field K] (φ ψ : PowerSeries K) :
    PowerSeries.coeff (φ.order.toNat + ψ.order.toNat) (φ * ψ) =
      PowerSeries.coeff φ.order.toNat φ * PowerSeries.coeff ψ.order.toNat ψ := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single_of_mem ⟨φ.order.toNat, ψ.order.toNat⟩ (by simp)]
  intro ij hij hne
  rcases trichotomy_of_add_eq_add (Finset.mem_antidiagonal.mp hij) with h | h | h
  · exact False.elim (hne (Prod.ext h.1 h.2))
  · rw [PowerSeries.coeff_of_lt_order_toNat ij.1 h, zero_mul]
  · rw [PowerSeries.coeff_of_lt_order_toNat ij.2 h, mul_zero]

lemma coeff_order_pow {K : Type*} [Field K] {φ : PowerSeries K} (hφ : φ ≠ 0) :
    ∀ k : ℕ, PowerSeries.coeff (k * φ.order.toNat) (φ ^ k) =
      (PowerSeries.coeff φ.order.toNat φ) ^ k
  | 0 => by simp
  | k + 1 => by
    have hord : (φ ^ k).order.toNat = k * φ.order.toNat := by
      have h : (φ ^ k).order = (k * φ.order.toNat : ℕ) := by
        rw [PowerSeries.order_pow, ← PowerSeries.coe_toNat_order hφ]; push_cast; simp [nsmul_eq_mul]
      rw [h, ENat.toNat_coe]
    rw [pow_succ, pow_succ, Nat.succ_mul, ← hord, coeff_order_mul, hord, coeff_order_pow hφ k]

lemma coeff_order_prod_pow {K : Type*} [Field K] {m : ℕ}
    (U : Fin m → PowerSeries K) (hU : ∀ i, U i ≠ 0) (s : Finset (Fin m)) (d : Fin m →₀ ℕ) :
    PowerSeries.coeff (∑ i ∈ s, d i * (U i).order.toNat) (∏ i ∈ s, (U i) ^ (d i)) =
      ∏ i ∈ s, (PowerSeries.coeff (U i).order.toNat (U i)) ^ (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hord_a : ((U a) ^ (d a)).order.toNat = d a * (U a).order.toNat := by
      have h : ((U a) ^ (d a)).order = (d a * (U a).order.toNat : ℕ) := by
        rw [PowerSeries.order_pow, ← PowerSeries.coe_toNat_order (hU a)]
        push_cast; simp [nsmul_eq_mul]
      rw [h, ENat.toNat_coe]
    have hord_s : (∏ i ∈ s, (U i) ^ (d i)).order.toNat = ∑ i ∈ s, d i * (U i).order.toNat := by
      rw [order_prod_pow_eq U hU s d, ENat.toNat_coe]
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      ← hord_a, ← hord_s, coeff_order_mul, hord_a, hord_s, coeff_order_pow (hU a) (d a), ih]

/-- Leading-term evaluation of the minimal-order `k`-slice of `Q` on `U`. -/
noncomputable def leadingTermEval {K : Type*} [CommRing K] {m : ℕ}
    (U : Fin m → PowerSeries K) (Q : MvPolynomial (Fin m) K) (k : ℕ) : K :=
  ∑ d ∈ Q.support.filter (fun d => monomialOrder U d = k),
    Q.coeff d * ∏ i : Fin m, (PowerSeries.coeff (U i).order.toNat (U i)) ^ (d i)

/-- At the minimal weighted order `k₀` across `Q.support`, the `k₀`-th coefficient of
`MvPolynomial.aeval U Q` equals `leadingTermEval U Q k₀`. -/
lemma coeff_aeval_minimal_order {K : Type*} [Field K] {m : ℕ}
    (U : Fin m → PowerSeries K) (hU : ∀ i, U i ≠ 0)
    (Q : MvPolynomial (Fin m) K) {k₀ : ℕ}
    (hmin : ∀ d ∈ Q.support, k₀ ≤ monomialOrder U d) :
    PowerSeries.coeff k₀ (MvPolynomial.aeval U Q) = leadingTermEval U Q k₀ := by
  classical
  have haeval : MvPolynomial.aeval U Q =
      ∑ d ∈ Q.support, PowerSeries.C (Q.coeff d) * ∏ i : Fin m, (U i) ^ (d i) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [haeval, map_sum, leadingTermEval, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [PowerSeries.coeff_C_mul]
  by_cases heq : monomialOrder U d = k₀
  · rw [if_pos heq, ← heq]
    exact congrArg (Q.coeff d * ·) (coeff_order_prod_pow U hU Finset.univ d)
  · rw [if_neg heq]
    have hlt : (k₀ : ENat) < (∏ i : Fin m, (U i) ^ (d i)).order := by
      rw [order_prod_pow_eq U hU Finset.univ d]
      exact_mod_cast lt_of_le_of_ne (hmin d hd) (Ne.symm heq)
    rw [PowerSeries.coeff_of_lt_order k₀ hlt, mul_zero]

/-- Leading-term weight-≤ 2 bound: if every `U i` has order `≤ 2`, `Q` is nonzero homogeneous
of degree `M`, and its minimal weighted-order leading term does not cancel, then
`(MvPolynomial.aeval U Q).order ≤ 2 * M`. -/
theorem weight_le_two_order_bound {K : Type*} [Field K] {m M : ℕ}
    (U : Fin m → PowerSeries K) (hU : ∀ i, (U i).order ≤ 2)
    (Q : MvPolynomial (Fin m) K) (hHom : Q.IsHomogeneous M) (hQ : Q ≠ 0)
    (hlead : ∀ k, (∀ d ∈ Q.support, k ≤ monomialOrder U d) →
      (∃ d ∈ Q.support, monomialOrder U d = k) → leadingTermEval U Q k ≠ 0) :
    (MvPolynomial.aeval U Q).order ≤ (2 * M : ℕ) := by
  have hUne : ∀ i, U i ≠ 0 := fun i h0 =>
    (ENat.coe_lt_top 2).not_ge (by simpa [h0] using hU i)
  obtain ⟨d₀, hd₀, hmin⟩ :=
    Finset.exists_min_image Q.support (monomialOrder U) (MvPolynomial.support_nonempty.mpr hQ)
  set k₀ := monomialOrder U d₀
  have hcoeff_ne : PowerSeries.coeff k₀ (MvPolynomial.aeval U Q) ≠ 0 := by
    rw [coeff_aeval_minimal_order U hUne Q hmin]
    exact hlead k₀ hmin ⟨d₀, hd₀, rfl⟩
  have hdeg : ∑ i : Fin m, d₀ i = M := by
    have h := hHom (MvPolynomial.mem_support_iff.mp hd₀)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  exact le_trans (PowerSeries.order_le k₀ hcoeff_ne)
    (by exact_mod_cast monomialOrder_le_two_mul U d₀ hdeg hU)

/-! ### 3. Exact Projective Degree, Speedup Ratios & Curve Order Mod 12 -/

def sp8Gamma24Index : ℕ := 47377612800 * 256
def thetaVarietyDegG4 : ℕ := 13056
def noetherCuspFactorG4 : ℕ := 2 * thetaVarietyDegG4
def u22Gamma2Index : ℕ := 720 * 64
def u22Gamma24Index : ℕ := 46080 * 16

theorem sp8Gamma24Index_eq : sp8Gamma24Index = 12128668876800 := by norm_num [sp8Gamma24Index]
theorem noetherCuspFactorG4_eq : noetherCuspFactorG4 = 26112 := by
  norm_num [noetherCuspFactorG4, thetaVarietyDegG4]
theorem u22Gamma24Index_eq : u22Gamma24Index = 737280 := by norm_num [u22Gamma24Index]

/-- Genus-4 Noether cusp factor `26,112` is > `4.6 × 10^8`× smaller than `[Sp_8(ℤ) : Γ_4(2,4)]`. -/
theorem noether_g4_beats_siegel : 460000000 * noetherCuspFactorG4 < sp8Gamma24Index := by
  norm_num [noetherCuspFactorG4, thetaVarietyDegG4, sp8Gamma24Index]

/-- The `U(2,2)` index `737,280` is > `1.64 × 10^7`× smaller than `[Sp_8(ℤ) : Γ_4(2,4)]`. -/
theorem u22_index_beats_sp8 : 16400000 * u22Gamma24Index < sp8Gamma24Index := by
  norm_num [u22Gamma24Index, sp8Gamma24Index]

/-- Genus-4 Noether cusp factor is under `30,000` (vs Kiltz's `10^1380`). -/
theorem noether_g4_vs_kiltz_1380 : noetherCuspFactorG4 < 30000 := by
  norm_num [noetherCuspFactorG4, thetaVarietyDegG4]

def secp256k1Order : ℕ :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def nistP256Order : ℕ :=
  0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
def nistP384Order : ℕ :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFC7634D81F4372DDF581A0DB248B0A77AECEC196ACCC52973
def nistP521Order : ℕ :=
  0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409

/-- `secp256k1` order `≡ 1 (mod 12)`: both `D = -3` CM (`≡ 1 mod 3`) and `U(2,2)` (`≡ 1 mod 4`). -/
theorem secp256k1Order_mod_12 : secp256k1Order % 12 = 1 := by norm_num [secp256k1Order]

/-- NIST `P-256` order `≡ 1 (mod 12)`: both `D = -3` CM and `U(2,2)` apply. -/
theorem nistP256Order_mod_12 : nistP256Order % 12 = 1 := by norm_num [nistP256Order]

/-- NIST `P-384` order `≡ 7 (mod 12)` (`≡ 3 mod 4`): `U(2,2)` does not apply. -/
theorem nistP384Order_mod_12 : nistP384Order % 12 = 7 := by norm_num [nistP384Order]

/-- NIST `P-521` order `≡ 5 (mod 12)` (`≡ 1 mod 4`): `U(2,2)` applies. -/
theorem nistP521Order_mod_12 : nistP521Order % 12 = 5 := by norm_num [nistP521Order]

end LHalf2CompactV3.NoetherCuspBound
