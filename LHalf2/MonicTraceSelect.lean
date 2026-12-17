import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring

/-!
# Characteristic-Free Monic Trace Selection & Companion Degree Bound (Sections 8–9)
Formalizes Lemma 8.1, Eq. (8.4), and Proposition 9.1 of Kiltz's L[1/2, 2] paper.
-/

namespace LHalf2.MonicTraceSelect

open scoped BigOperators
open Polynomial

section DividedDifference
variable {R : Type*} [CommRing R]

/-- Divided difference polynomial `q(T) = (f(T) - f(a)) / (T - a)` over any `CommRing R`. -/
noncomputable def dividedDiff (f : R[X]) (a : R) : R[X] := f /ₘ (X - C a)

theorem X_sub_C_mul_dividedDiff_add (f : R[X]) (a : R) :
    (X - C a) * dividedDiff f a + C (f.eval a) = f := by
  rw [add_comm, ← modByMonic_X_sub_C_eq_C_eval f a]; exact modByMonic_add_div f (X - C a)

theorem X_sub_C_mul_dividedDiff (f : R[X]) (a : R) (ha : f.eval a = 0) :
    (X - C a) * dividedDiff f a = f := by
  have h := X_sub_C_mul_dividedDiff_add f a; rwa [ha, map_zero, add_zero] at h

theorem dividedDiff_eval (f : R[X]) (a : R) :
    (dividedDiff f a).eval a = f.derivative.eval a := by
  have h := congrArg (fun p : R[X] => p.derivative.eval a) (X_sub_C_mul_dividedDiff_add f a)
  simpa [derivative_add, derivative_mul, derivative_sub, derivative_X, derivative_C] using h
end DividedDifference

section MonicTrace
variable {R : Type*} [CommRing R]

noncomputable def monicTrace (f g : R[X]) : R :=
  LinearMap.trace R (AdjoinRoot f) (LinearMap.mulLeft R (AdjoinRoot.mk f g))

private lemma mk_dividedDiff_mul (f : R[X]) (a : R) (ha : f.eval a = 0) (h : R[X]) :
    AdjoinRoot.mk f (dividedDiff f a) * AdjoinRoot.mk f h =
      h.eval a • AdjoinRoot.mk f (dividedDiff f a) := by
  have hmul : dividedDiff f a * h = f * dividedDiff h a + C (h.eval a) * dividedDiff f a := by
    conv_lhs => rw [← X_sub_C_mul_dividedDiff_add h a]
    rw [mul_add, ← mul_assoc, mul_comm (dividedDiff f a) (X - C a),
        X_sub_C_mul_dividedDiff f a ha, mul_comm (dividedDiff f a)]
  rw [← map_mul, hmul, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add,
      map_mul, AdjoinRoot.mk_C, Algebra.smul_def]; rfl

theorem monicTrace_dividedDiff_mul (f : R[X]) (hf : f.Monic) (a : R) (ha : f.eval a = 0) (g : R[X]) :
    LinearMap.trace R (AdjoinRoot f) (LinearMap.mulLeft R (AdjoinRoot.mk f (dividedDiff f a * g))) =
      f.derivative.eval a * g.eval a := by
  let pb := AdjoinRoot.powerBasis' hf
  have hbi : ∀ i : Fin pb.dim, pb.basis i = AdjoinRoot.mk f (X ^ (i : ℕ)) := fun i => by
    rw [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X, ← map_pow]
  rw [LinearMap.trace_eq_matrix_trace R pb.basis, Matrix.trace]
  have hdiag : ∀ i : Fin pb.dim,
      (LinearMap.toMatrix pb.basis pb.basis
        (LinearMap.mulLeft R (AdjoinRoot.mk f (dividedDiff f a * g)))) i i =
        g.eval a * (pb.basis.repr (AdjoinRoot.mk f (dividedDiff f a)) i * a ^ (i : ℕ)) := fun i => by
    rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, hbi i, map_mul (AdjoinRoot.mk f),
        mul_assoc, ← map_mul (AdjoinRoot.mk f), mk_dividedDiff_mul f a ha (g * X ^ (i : ℕ)),
        map_smul, Finsupp.smul_apply, smul_eq_mul, eval_mul, eval_pow, eval_X]; ring
  simp only [Matrix.diag_apply, hdiag, ← Finset.mul_sum]
  have ha' : f.eval₂ (RingHom.id R) a = 0 := by simpa [eval₂_id] using ha
  let φ : AdjoinRoot f →+* R := AdjoinRoot.lift (RingHom.id R) a ha'
  have hφ_smul : ∀ (c : R) (x : AdjoinRoot f), φ (c • x) = c * φ x := fun c x => by
    rw [Algebra.smul_def, map_mul]; exact congrArg (· * φ x) (AdjoinRoot.lift_of (x := c) ha')
  have hsum : (∑ i : Fin pb.dim, pb.basis.repr (AdjoinRoot.mk f (dividedDiff f a)) i * a ^ (i : ℕ)) =
      (dividedDiff f a).eval a := by
    have hrepr := congrArg φ (pb.basis.sum_repr (AdjoinRoot.mk f (dividedDiff f a)))
    rw [map_sum] at hrepr
    have hL : (∑ i : Fin pb.dim, φ (pb.basis.repr (AdjoinRoot.mk f (dividedDiff f a)) i • pb.basis i)) =
        ∑ i : Fin pb.dim, pb.basis.repr (AdjoinRoot.mk f (dividedDiff f a)) i * a ^ (i : ℕ) :=
      Finset.sum_congr rfl fun i _ => by
        rw [hφ_smul, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen, map_pow, AdjoinRoot.lift_root]
    rw [hL, show φ (AdjoinRoot.mk f (dividedDiff f a)) = (dividedDiff f a).eval a by
      simp [φ, AdjoinRoot.lift_mk, eval₂_id]] at hrepr; exact hrepr
  rw [hsum, dividedDiff_eval, mul_comm]

lemma monicTrace_add (f g₁ g₂ : R[X]) : monicTrace f (g₁ + g₂) = monicTrace f g₁ + monicTrace f g₂ := by
  have h : LinearMap.mulLeft R (AdjoinRoot.mk f (g₁ + g₂)) =
      LinearMap.mulLeft R (AdjoinRoot.mk f g₁) + LinearMap.mulLeft R (AdjoinRoot.mk f g₂) := by
    ext x; simp [map_add, add_mul]
  rw [monicTrace, h, map_add]; rfl

lemma monicTrace_C_mul (f : R[X]) (c : R) (g : R[X]) : monicTrace f (C c * g) = c * monicTrace f g := by
  have h : LinearMap.mulLeft R (AdjoinRoot.mk f (C c * g)) = c • LinearMap.mulLeft R (AdjoinRoot.mk f g) := by
    ext x; simp [LinearMap.mulLeft_apply, AdjoinRoot.mk_C, Algebra.smul_def]
  simp only [monicTrace, h, map_smul, smul_eq_mul]

lemma monicTrace_sum {ι : Type*} (f : R[X]) (t : Finset ι) (g : ι → R[X]) :
    monicTrace f (∑ i ∈ t, g i) = ∑ i ∈ t, monicTrace f (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [monicTrace]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, monicTrace_add, ih]
end MonicTrace

section IteratedTrace
variable {R : Type*} [CommRing R] {s : ℕ}

noncomputable def embedVar (i : Fin s) : R[X] →ₐ[R] MvPolynomial (Fin s) R :=
  Polynomial.aeval (MvPolynomial.X i)

/-- Iterated trace `Tr_{E/R}` on `MvPolynomial (Fin s) R` over `E = ⨂_i R[t_i]/(f_i)`. -/
noncomputable def iterTrace (f : Fin s → R[X]) : MvPolynomial (Fin s) R →ₗ[R] R :=
  Finsupp.lsum R fun e : Fin s →₀ ℕ =>
    LinearMap.toSpanSingleton R R (∏ i : Fin s, monicTrace (f i) (X ^ e i))

@[simp] lemma iterTrace_monomial (f : Fin s → R[X]) (e : Fin s →₀ ℕ) (c : R) :
    iterTrace f (MvPolynomial.monomial e c) = c * ∏ i : Fin s, monicTrace (f i) (X ^ e i) := by
  change Finsupp.lsum R _ (Finsupp.single e c) = _; simp [Finsupp.lsum_single]

theorem iterTrace_prod_embed (f g : Fin s → R[X]) :
    iterTrace f (∏ i : Fin s, embedVar i (g i)) = ∏ i : Fin s, monicTrace (f i) (g i) := by
  let N : ℕ := (Finset.univ.sup fun i => (g i).natDegree) + 1
  have hgN : ∀ i : Fin s, g i = ∑ k : Fin N, C ((g i).coeff k.val) * X ^ k.val := fun i => by
    rw [Fin.sum_univ_eq_sum_range (fun k => C ((g i).coeff k) * X ^ k) N]
    exact (g i).as_sum_range_C_mul_X_pow'
      (Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (g j).natDegree) (Finset.mem_univ i)))
  have hEmb : ∀ i : Fin s,
      embedVar i (g i) = ∑ k : Fin N, MvPolynomial.C ((g i).coeff k.val) * MvPolynomial.X i ^ k.val := fun i => by
    conv_lhs => rw [hgN i]; simp [embedVar, map_sum, map_mul, map_pow]
  simp_rw [hEmb]; rw [Fintype.prod_sum, map_sum]
  have hterm : ∀ φ : Fin s → Fin N,
      iterTrace f (∏ i : Fin s, MvPolynomial.C ((g i).coeff (φ i).val) * MvPolynomial.X i ^ (φ i).val) =
        ∏ i : Fin s, (g i).coeff (φ i).val * monicTrace (f i) (X ^ (φ i).val) := fun φ => by
    rw [Finset.prod_mul_distrib, ← map_prod]
    let e : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (φ i).val)
    have hmon : MvPolynomial.C (∏ i : Fin s, (g i).coeff (φ i).val) *
        (∏ i : Fin s, (MvPolynomial.X i : MvPolynomial (Fin s) R) ^ (φ i).val) =
        MvPolynomial.monomial e (∏ i : Fin s, (g i).coeff (φ i).val) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]; rfl
    rw [hmon, iterTrace_monomial, ← Finset.prod_mul_distrib]; rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i (k : Fin N) => (g i).coeff k.val * monicTrace (f i) (X ^ k.val))]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_rhs => rw [hgN i]; rw [monicTrace_sum]
  exact Finset.sum_congr rfl fun k _ => (monicTrace_C_mul (f i) _ _).symm

theorem iterTrace_dividedDiff_mul (f : Fin s → R[X]) (hf : ∀ i, (f i).Monic)
    (a : Fin s → R) (ha : ∀ i, (f i).eval (a i) = 0) (G : MvPolynomial (Fin s) R) :
    iterTrace f (G * ∏ i : Fin s, embedVar i (dividedDiff (f i) (a i))) =
      MvPolynomial.eval a G * ∏ i : Fin s, (f i).derivative.eval (a i) := by
  conv_lhs => rw [G.as_sum]; rw [Finset.sum_mul, map_sum]
  conv_rhs => rw [G.as_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hmon : MvPolynomial.monomial e (G.coeff e) =
      MvPolynomial.C (G.coeff e) * ∏ i : Fin s, embedVar i (X ^ e i) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]; simp [embedVar]
  conv_lhs => rw [hmon]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  have hmul : (∏ i : Fin s, embedVar i (X ^ e i) * embedVar i (dividedDiff (f i) (a i))) =
      ∏ i : Fin s, embedVar i (dividedDiff (f i) (a i) * X ^ e i) :=
    Finset.prod_congr rfl fun i _ => by rw [← map_mul, mul_comm]
  rw [hmul, MvPolynomial.C_mul', map_smul, smul_eq_mul, iterTrace_prod_embed]
  have h1 : ∀ i : Fin s, monicTrace (f i) (dividedDiff (f i) (a i) * X ^ e i) =
      (f i).derivative.eval (a i) * a i ^ e i := fun i => by
    simpa [monicTrace, eval_pow, eval_X] using monicTrace_dividedDiff_mul (f i) (hf i) (a i) (ha i) (X ^ e i)
  simp_rw [h1, Finset.prod_mul_distrib, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]; ring

/-- Eq. (8.4): homogenized evaluation yields `Pval * ∏ i, f_i'(a_i) ^ (K + 1)`. -/
theorem iterTrace_homogenized_eq (f : Fin s → R[X]) (hf : ∀ i, (f i).Monic)
    (a : Fin s → R) (ha : ∀ i, (f i).eval (a i) = 0) (G : MvPolynomial (Fin s) R) (Pval : R) (K : ℕ)
    (hG : MvPolynomial.eval a G = Pval * ∏ i : Fin s, (f i).derivative.eval (a i) ^ K) :
    iterTrace f (G * ∏ i : Fin s, embedVar i (dividedDiff (f i) (a i))) =
      Pval * ∏ i : Fin s, (f i).derivative.eval (a i) ^ (K + 1) := by
  rw [iterTrace_dividedDiff_mul f hf a ha G, hG, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; exact Finset.prod_congr rfl fun i _ => by rw [pow_succ]
end IteratedTrace

section CompanionMatrixAndDegree
variable {R : Type*} [CommRing R]

def companionMatrix (f : R[X]) : Matrix (Fin f.natDegree) (Fin f.natDegree) R :=
  Matrix.of fun i j =>
    if j.val + 1 = f.natDegree then -f.coeff i.val else if i.val = j.val + 1 then 1 else 0

theorem toMatrix_mulLeft_root (f : R[X]) (hf : f.Monic) :
    LinearMap.toMatrix (AdjoinRoot.powerBasis' hf).basis (AdjoinRoot.powerBasis' hf).basis
      (LinearMap.mulLeft R (AdjoinRoot.root f)) = companionMatrix f := by
  have hbi : ∀ k : Fin (AdjoinRoot.powerBasis' hf).dim,
      (AdjoinRoot.powerBasis' hf).basis k = AdjoinRoot.root f ^ (k : ℕ) := fun k => by
    rw [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  ext i j; rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, hbi j, ← pow_succ']
  by_cases hj : j.val + 1 = f.natDegree
  · have hpow : AdjoinRoot.root f ^ (j.val + 1) =
        ∑ k : Fin (AdjoinRoot.powerBasis' hf).dim, (-f.coeff k.val) • (AdjoinRoot.powerBasis' hf).basis k := by
      have hf0 : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
      conv at hf0 => lhs; arg 2; rw [f.as_sum_range_C_mul_X_pow, Finset.sum_range_succ]
      rw [hf.coeff_natDegree, C_1, one_mul, map_add, map_sum, map_pow, AdjoinRoot.mk_X] at hf0
      have hsum : (∑ k ∈ Finset.range f.natDegree, AdjoinRoot.mk f (C (f.coeff k) * X ^ k)) =
          ∑ k ∈ Finset.range f.natDegree, f.coeff k • AdjoinRoot.root f ^ k :=
        Finset.sum_congr rfl fun k _ => by
          rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
      rw [hsum] at hf0
      rw [hj, eq_neg_of_add_eq_zero_right hf0, ← Finset.sum_neg_distrib,
          ← Fin.sum_univ_eq_sum_range (fun k => -(f.coeff k • AdjoinRoot.root f ^ k)) f.natDegree]
      exact Finset.sum_congr rfl fun k _ => by rw [hbi k, neg_smul]
    rw [hpow, map_sum, Finsupp.finset_sum_apply]
    have hterm : ∀ k : Fin (AdjoinRoot.powerBasis' hf).dim,
        (AdjoinRoot.powerBasis' hf).basis.repr ((-f.coeff k.val) • (AdjoinRoot.powerBasis' hf).basis k) i =
        if k = i then -f.coeff k.val else 0 := fun k => by
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, (AdjoinRoot.powerBasis' hf).basis.repr_self,
          Finsupp.single_apply]; by_cases hki : k = i <;> simp [hki]
    simp_rw [hterm]; simp [companionMatrix, hj]
  · have hlt : j.val + 1 < (AdjoinRoot.powerBasis' hf).dim := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt j.isLt) hj
    let j' : Fin (AdjoinRoot.powerBasis' hf).dim := ⟨j.val + 1, hlt⟩
    rw [← hbi j', (AdjoinRoot.powerBasis' hf).basis.repr_self]
    simp only [companionMatrix, Matrix.of_apply, hj, ↓reduceIte, Finsupp.single_apply, Fin.ext_iff, j']
    by_cases hij : i.val = j.val + 1 <;> simp [hij, eq_comm]

theorem monicTrace_X_pow_eq_companion_trace (f : R[X]) (hf : f.Monic) (k : ℕ) :
    LinearMap.trace R (AdjoinRoot f) (LinearMap.mulLeft R (AdjoinRoot.root f ^ k)) =
      Matrix.trace (companionMatrix f ^ k) := by
  rw [LinearMap.trace_eq_matrix_trace R (AdjoinRoot.powerBasis' hf).basis]
  have hmul : LinearMap.mulLeft R (AdjoinRoot.root f ^ k) = (LinearMap.mulLeft R (AdjoinRoot.root f)) ^ k := by
    induction k with
    | zero => ext x; simp
    | succ k ih => ext x; rw [pow_succ, pow_succ, Module.End.mul_apply, ← ih]; simp [LinearMap.mulLeft_apply]
  rw [hmul, ← LinearMap.toMatrix_pow, toMatrix_mulLeft_root f hf]; convert rfl

theorem totalDegree_matrix_pow_le {σ : Type*} {d B : ℕ}
    (M : Matrix (Fin d) (Fin d) (MvPolynomial σ R)) (hM : ∀ i j, (M i j).totalDegree ≤ B) :
    ∀ (k : ℕ) (i j : Fin d), ((M ^ k) i j).totalDegree ≤ k * B := by
  intro k; induction k with
  | zero => intro i j; by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
      intro i j; rw [pow_succ, Matrix.mul_apply, Nat.succ_mul]
      exact le_trans (MvPolynomial.totalDegree_finset_sum _ _)
        (Finset.sup_le_iff.mpr fun l _ => le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add (ih i l) (hM l j)))

theorem totalDegree_trace_matrix_pow_le {σ : Type*} {d B : ℕ}
    (M : Matrix (Fin d) (Fin d) (MvPolynomial σ R)) (hM : ∀ i j, (M i j).totalDegree ≤ B) (k : ℕ) :
    (Matrix.trace (M ^ k)).totalDegree ≤ k * B :=
  le_trans (MvPolynomial.totalDegree_finset_sum _ _)
    (Finset.sup_le_iff.mpr fun i _ => totalDegree_matrix_pow_le M hM k i i)

def traceDegBound (E1 K_P s K : ℕ) : ℕ := (1 + E1) * K_P + s * (K + 1) * E1

theorem traceDegBound_spec (E1 K_P s K d_ext d_t : ℕ)
    (hext : d_ext ≤ K_P + s * (K + 1) * E1) (ht : d_t ≤ K_P) :
    d_ext + E1 * d_t ≤ traceDegBound E1 K_P s K := by
  have h1 : E1 * d_t ≤ E1 * K_P := Nat.mul_le_mul_left E1 ht
  have h2 : traceDegBound E1 K_P s K = K_P + s * (K + 1) * E1 + E1 * K_P := by unfold traceDegBound; ring
  omega

end CompanionMatrixAndDegree
end LHalf2.MonicTraceSelect
