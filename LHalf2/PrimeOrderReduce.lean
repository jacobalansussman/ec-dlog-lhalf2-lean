import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-! # Reduction to Prime Order (Section 22, arXiv:2612.03048v1) -/

namespace LHalf2.PrimeOrderReduce
variable {E : Type*} [AddCommGroup E]

private lemma addOrderOf_nsmul_eq_div {P : E} {d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (hord : addOrderOf P = d * q) : addOrderOf (d • P) = q := by
  rw [addOrderOf_eq_iff hq]
  refine ⟨by rw [← mul_nsmul', mul_comm, ← hord, addOrderOf_nsmul_eq_zero], fun n hlt hn h0 => ?_⟩
  have hdvd : d * q ∣ d * n := hord ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by simpa [mul_nsmul] using h0)
  exact absurd (Nat.le_of_dvd hn ((mul_dvd_mul_iff_left hd.ne').mp hdvd)) (not_le_of_gt hlt)

private lemma nsmul_eq_mod_addOrderOf {P : E} {a b : ℕ} (ha : a < addOrderOf P)
    (h : a • P = b • P) : a = b % addOrderOf P := by
  have hb := Nat.mod_lt b (lt_of_le_of_lt (Nat.zero_le a) ha)
  have heq : a • P = (b % addOrderOf P) • P := by rw [mod_addOrderOf_nsmul, h]
  have hinj : ∀ u v, u ≤ v → v < addOrderOf P → u • P = v • P → u = v := fun u v huv hv he => by
    have h1 : (v - u) • P + u • P = 0 + u • P := by rw [← add_nsmul, Nat.sub_add_cancel huv, ← he, zero_add]
    by_contra hne; exact absurd (Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne huv hne))
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (add_right_cancel h1))) (by omega)
  exact (le_total a _).elim (fun hle => hinj a _ hle hb heq) (fun hle => (hinj _ a hle ha heq.symm).symm)

private lemma prod_pos_of_pos (l : List ℕ) (h : ∀ x ∈ l, 0 < x) : 0 < l.prod := by
  induction l with | nil => simp | cons a t ih => exact Nat.mul_pos (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private lemma coprime_pow_prod {ℓ a : ℕ} (hℓ : ℓ.Prime) {l : List (ℕ × ℕ)} (hp : ∀ pa ∈ l, pa.1.Prime)
    (hnot : ℓ ∉ l.map Prod.fst) : Nat.Coprime (ℓ ^ a) (l.map fun pa => pa.1 ^ pa.2).prod := by
  induction l with | nil => simp | cons pa rest ih =>
    simp only [List.map_cons, List.prod_cons, List.mem_cons, not_or] at hnot ⊢
    exact (((Nat.coprime_primes hℓ (hp pa (List.mem_cons_self ..))).mpr hnot.1).pow a pa.2).mul_right (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hnot.2)

/-! ### 1. Order extraction from a known prime factorization -/

def extractOrder [DecidableEq E] (P : E) : ℕ → List ℕ → ℕ
  | cur, [] => cur
  | cur, p :: ps => if (cur / p) • P = 0 then extractOrder P (cur / p) ps else extractOrder P cur ps

private lemma extractOrder_inv [DecidableEq E] (P : E) :
    ∀ (ps : List ℕ) (cur : ℕ), 0 < cur → addOrderOf P ∣ cur → ps.prod ∣ cur →
      cur / addOrderOf P ∣ ps.prod → (∀ p ∈ ps, p.Prime) → extractOrder P cur ps = addOrderOf P
  | [], cur, _, hdvd, _, hq, _ => by
      simp only [extractOrder, List.prod_nil] at hq ⊢
      have := Nat.mul_div_cancel' hdvd; rw [Nat.eq_one_of_dvd_one hq, mul_one] at this; exact this.symm
  | p :: ps, cur, hcur, hdvd, hpd, hq, hpr => by
      have hp := hpr p (List.mem_cons_self ..); have hps := fun q h => hpr q (List.mem_cons_of_mem _ h)
      rw [List.prod_cons] at hpd hq
      have hpd1 : p ∣ cur := dvd_trans (dvd_mul_right p ps.prod) hpd
      have hcp := Nat.div_pos (Nat.le_of_dvd hcur hpd1) hp.pos
      have hpsd : ps.prod ∣ cur / p := let ⟨k, hk⟩ := hpd; ⟨k, by rw [show cur = p * (ps.prod * k) by rw [hk]; ring, Nat.mul_div_cancel_left _ hp.pos]⟩
      simp only [extractOrder]; split_ifs with hzero
      · have hm' := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero
        have hmul : p * ((cur / p) / addOrderOf P) = cur / addOrderOf P :=
          Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos hm' hcp) <| by
            rw [mul_left_comm, Nat.mul_div_cancel' hm', Nat.mul_div_cancel' hpd1, Nat.mul_div_cancel' hdvd]
        exact extractOrder_inv P ps (cur / p) hcp hm' hpsd ((mul_dvd_mul_iff_left hp.ne_zero).mp (hmul.symm ▸ hq)) hps
      · have hnd : ¬ (p ∣ cur / addOrderOf P) := fun ⟨t, ht⟩ => hzero <| addOrderOf_dvd_iff_nsmul_eq_zero.mp
          ⟨t, by rw [show cur = p * (addOrderOf P * t) by rw [← Nat.mul_div_cancel' hdvd, ht]; ring, Nat.mul_div_cancel_left _ hp.pos]⟩
        exact extractOrder_inv P ps cur hcur hdvd (dvd_trans (dvd_mul_left _ _) hpd)
          ((hp.coprime_iff_not_dvd.mpr hnd).symm.dvd_of_dvd_mul_left hq) hps

theorem extractOrder_eq_addOrderOf [DecidableEq E] (P : E) (N : ℕ) (factors : List ℕ)
    (hN : 0 < N) (hkill : N • P = 0) (hprime : ∀ p ∈ factors, p.Prime) (hprod : factors.prod = N) :
    extractOrder P N factors = addOrderOf P := by
  subst hprod; have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill
  exact extractOrder_inv P factors factors.prod hN hdvd (dvd_refl _) (Nat.div_dvd_of_dvd hdvd) hprime

/-! ### 2. Prime-power Pohlig–Hellman digit lifting -/

def PrimeOracleSpec (solvePrime : E → E → Option ℕ) (ℓ : ℕ) (P₀ : E) : Prop :=
  ∀ R : E, match solvePrime P₀ R with | some c => c < ℓ ∧ c • P₀ = R | none => ∀ c : ℕ, c • P₀ ≠ R

def pohligHellmanLoop (solvePrime : E → E → Option ℕ) (ℓ a : ℕ) (P' Q' : E) : ℕ → ℕ → Option ℕ
  | 0, x => some x
  | k + 1, x => match solvePrime (ℓ ^ (a - 1) • P') (ℓ ^ k • (Q' - x • P')) with
      | none => none | some c => pohligHellmanLoop solvePrime ℓ a P' Q' k (x + ℓ ^ (a - (k + 1)) * c)

def pohligHellmanPrimePower [DecidableEq E] (solvePrime : E → E → Option ℕ) (ℓ a : ℕ) (P' Q' : E) : Option ℕ :=
  match pohligHellmanLoop solvePrime ℓ a P' Q' a 0 with
  | some r => if r < ℓ ^ a ∧ r • P' = Q' then some r else none | none => none

private lemma pohligHellmanLoop_complete (solvePrime : E → E → Option ℕ) {ℓ a : ℕ}
    (hℓ : 0 < ℓ) (ha : 0 < a) {P' Q' : E} (hord : addOrderOf P' = ℓ ^ a)
    (hspec : PrimeOracleSpec solvePrime ℓ (ℓ ^ (a - 1) • P')) {y : ℕ} (hy_lt : y < ℓ ^ a) (hy_eq : y • P' = Q') :
    ∀ k, k ≤ a → pohligHellmanLoop solvePrime ℓ a P' Q' k (y % ℓ ^ (a - k)) = some y
  | 0, _ => by simp only [pohligHellmanLoop, Nat.sub_zero, Nat.mod_eq_of_lt hy_lt]
  | k + 1, hk => by
      simp only [pohligHellmanLoop]
      set j := a - (k + 1); set x := y % ℓ ^ j; set q := y / ℓ ^ j; set c := q % ℓ
      have hp : ℓ ^ (a - 1) * ℓ = ℓ ^ a := by rw [← pow_succ, Nat.sub_add_cancel ha]
      have hR : c • (ℓ ^ (a - 1) • P') = ℓ ^ k • (Q' - x • P') := by
        have hsub : Q' - x • P' = (ℓ ^ j * q) • P' := by rw [← hy_eq, ← Nat.mod_add_div y (ℓ ^ j), add_nsmul, add_sub_cancel_left]
        have hmul : ℓ ^ j * q * ℓ ^ k = ℓ ^ (a - 1) * c + ℓ ^ a * (q / ℓ) :=
          calc ℓ ^ j * q * ℓ ^ k = ℓ ^ (k + j) * q := by rw [pow_add]; ring
            _ = ℓ ^ (a - 1) * (c + ℓ * (q / ℓ)) := by rw [show k + j = a - 1 by omega, Nat.mod_add_div]
            _ = ℓ ^ (a - 1) * c + ℓ ^ a * (q / ℓ) := by rw [← hp]; ring
        calc c • (ℓ ^ (a - 1) • P') = (ℓ ^ (a - 1) * c) • P' + (q / ℓ) • (ℓ ^ a • P') := by
              rw [← hord, addOrderOf_nsmul_eq_zero, nsmul_zero, add_zero, mul_nsmul]
          _ = ℓ ^ k • (Q' - x • P') := by rw [← mul_nsmul, ← add_nsmul, ← hmul, hsub, mul_nsmul]
      have hs := hspec (ℓ ^ k • (Q' - x • P'))
      cases hcall : solvePrime (ℓ ^ (a - 1) • P') (ℓ ^ k • (Q' - x • P')) with
      | none => rw [hcall] at hs; exact False.elim (hs c hR)
      | some c' =>
        rw [hcall] at hs; rcases hs with ⟨hc'_lt, hc'_eq⟩
        have hord0 := addOrderOf_nsmul_eq_div (d := ℓ ^ (a - 1)) (pow_pos hℓ _) hℓ (by rw [hord, ← hp])
        have hcc' : c' = c := by
          have := nsmul_eq_mod_addOrderOf (by rwa [hord0] : c' < addOrderOf _) (hc'_eq.trans hR.symm)
          rwa [hord0, Nat.mod_eq_of_lt (Nat.mod_lt q hℓ)] at this
        subst hcc'; dsimp only
        have hstep : x + ℓ ^ j * c = y % ℓ ^ (a - k) := by
          rw [show a - k = j + 1 by omega, pow_succ]
          have hlt : x + ℓ ^ j * c < ℓ ^ j * ℓ := lt_of_lt_of_le (Nat.add_lt_add_right (Nat.mod_lt y (pow_pos hℓ j)) _)
            (by rw [show ℓ ^ j + ℓ ^ j * c = ℓ ^ j * (c + 1) by ring]; exact Nat.mul_le_mul_left _ (Nat.mod_lt q hℓ))
          have hde : y = (x + ℓ ^ j * c) + (ℓ ^ j * ℓ) * (q / ℓ) := by
            have := (Nat.mod_add_div y (ℓ ^ j)).symm.trans (congrArg (x + ℓ ^ j * ·) (Nat.mod_add_div q ℓ).symm)
            rw [this]; ring
          conv_rhs => rw [hde, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        rw [hstep]; exact pohligHellmanLoop_complete solvePrime hℓ ha hord hspec hy_lt hy_eq k (by omega)

theorem pohligHellmanPrimePower_spec [DecidableEq E] (solvePrime : E → E → Option ℕ)
    {ℓ a : ℕ} (hℓ : 0 < ℓ) {P' Q' : E} (hord : addOrderOf P' = ℓ ^ a)
    (hspec : 0 < a → PrimeOracleSpec solvePrime ℓ (ℓ ^ (a - 1) • P')) :
    match pohligHellmanPrimePower solvePrime ℓ a P' Q' with
    | some x => x < ℓ ^ a ∧ x • P' = Q' | none => ∀ y : ℕ, y • P' ≠ Q' := by
  cases hres : pohligHellmanPrimePower solvePrime ℓ a P' Q' with
  | some x =>
    unfold pohligHellmanPrimePower at hres
    cases hloop : pohligHellmanLoop solvePrime ℓ a P' Q' a 0 with
    | none => rw [hloop] at hres; cases hres
    | some r => rw [hloop] at hres; dsimp only at hres; split_ifs at hres with hg; cases hres; exact hg
  | none =>
    intro y hy; unfold pohligHellmanPrimePower at hres
    have hy_lt := Nat.mod_lt y (pow_pos hℓ a)
    have hy_eq : (y % ℓ ^ a) • P' = Q' := by rw [← hy, ← hord, mod_addOrderOf_nsmul]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp only [pohligHellmanLoop, pow_zero, Nat.mod_one, zero_nsmul] at hy_eq hres; rw [if_pos ⟨Nat.one_pos, hy_eq⟩] at hres; cases hres
    · have hc := pohligHellmanLoop_complete solvePrime hℓ ha hord (hspec ha) hy_lt hy_eq a le_rfl
      simp only [Nat.sub_self, pow_zero, Nat.mod_one] at hc; rw [hc] at hres; dsimp only at hres; rw [if_pos ⟨hy_lt, hy_eq⟩] at hres; cases hres

/-! ### 3. CRT recombination across distinct prime powers -/

def pohligHellmanCRT [DecidableEq E] (solvePrime : ℕ → E → E → Option ℕ) (m : ℕ) (P Q : E) : List (ℕ × ℕ) → ℕ → ℕ → Option ℕ
  | [], accX, _ => some accX
  | (ℓ, a) :: rest, accX, accMod => match pohligHellmanPrimePower (solvePrime ℓ) ℓ a ((m / ℓ ^ a) • P) ((m / ℓ ^ a) • Q) with
      | none => none | some r => if hcop : Nat.Coprime accMod (ℓ ^ a) then
            pohligHellmanCRT solvePrime m P Q rest ((Nat.chineseRemainder hcop accX r).val % (accMod * ℓ ^ a)) (accMod * ℓ ^ a) else none

def pohligHellmanFull [DecidableEq E] (solvePrime : ℕ → E → E → Option ℕ) (pps : List (ℕ × ℕ)) (P Q : E) : Option ℕ :=
  let m := (pps.map fun pa => pa.1 ^ pa.2).prod
  if m • Q ≠ 0 then none else match pohligHellmanCRT solvePrime m P Q pps 0 1 with
    | some x => if x < m ∧ x • P = Q then some x else none | none => none

private lemma pohligHellmanCRT_complete [DecidableEq E] (solvePrime : ℕ → E → E → Option ℕ)
    {m : ℕ} {P Q : E} (hord : addOrderOf P = m) {y : ℕ} (hy_eq : y • P = Q) :
    ∀ (rest : List (ℕ × ℕ)) (accMod : ℕ), 0 < accMod → accMod * (rest.map fun pa => pa.1 ^ pa.2).prod = m →
      Nat.Coprime accMod (rest.map fun pa => pa.1 ^ pa.2).prod → (∀ pa ∈ rest, pa.1.Prime ∧ 0 < pa.2) →
      (rest.map Prod.fst).Nodup → (∀ pa ∈ rest, PrimeOracleSpec (solvePrime pa.1) pa.1 ((m / pa.1) • P)) →
      pohligHellmanCRT solvePrime m P Q rest (y % accMod) accMod = some (y % m)
  | [], _, _, hm, _, _, _, _ => by simp only [List.map_nil, List.prod_nil, mul_one] at hm; subst hm; rfl
  | (ℓ, a) :: rest, accMod, hacc, hm, hcop_all, hrest_p, hnodup, horacle => by
      obtain ⟨hℓ, ha⟩ := hrest_p (ℓ, a) (List.mem_cons_self ..); set q := ℓ ^ a
      simp only [List.map_cons, List.prod_cons] at hm hcop_all
      have hq_dvd : q ∣ m := ⟨accMod * (rest.map fun pa => pa.1 ^ pa.2).prod, by rw [← hm]; ring⟩
      have hm_pos : 0 < m := hm ▸ Nat.mul_pos hacc (Nat.mul_pos (pow_pos hℓ.pos a) (prod_pos_of_pos _ fun _ hx => by
        rcases List.mem_map.mp hx with ⟨pa, hpa, rfl⟩; exact pow_pos (hrest_p pa (List.mem_cons_of_mem _ hpa)).1.pos _))
      have hordP' := addOrderOf_nsmul_eq_div (Nat.div_pos (Nat.le_of_dvd hm_pos hq_dvd) (pow_pos hℓ.pos a))
        (pow_pos hℓ.pos a) (by rw [hord, Nat.div_mul_cancel hq_dvd])
      have hbase : ℓ ^ (a - 1) • ((m / q) • P) = (m / ℓ) • P := by
        rw [← mul_nsmul]; congr 1; obtain ⟨k, hk⟩ := hq_dvd
        rw [hk, Nat.mul_div_cancel_left _ (pow_pos hℓ.pos a), show q * k = ℓ * (ℓ ^ (a - 1) * k) by
          rw [show q = ℓ ^ (a - 1) * ℓ by rw [← pow_succ, Nat.sub_add_cancel ha]]; ring, Nat.mul_div_cancel_left _ hℓ.pos]; ring
      have hspec := pohligHellmanPrimePower_spec (solvePrime ℓ) hℓ.pos (Q' := (m / q) • Q) hordP'
        (fun _ => hbase ▸ horacle (ℓ, a) (List.mem_cons_self ..))
      have hcop := Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hcop_all
      have hyQ' : y • ((m / q) • P) = (m / q) • Q := by rw [← hy_eq, ← mul_nsmul, mul_comm, mul_nsmul]
      simp only [pohligHellmanCRT]
      cases hcall : pohligHellmanPrimePower (solvePrime ℓ) ℓ a ((m / q) • P) ((m / q) • Q) with
      | none => rw [hcall] at hspec; exact False.elim (hspec y hyQ')
      | some ri =>
        rw [hcall] at hspec; rcases hspec with ⟨hri_lt, hri_eq⟩; dsimp only; rw [dif_pos hcop]
        have hri_mod : ri = y % q := by
          have := nsmul_eq_mod_addOrderOf (by rwa [hordP'] : ri < addOrderOf _) (hri_eq.trans hyQ'.symm); rwa [hordP'] at this
        have hcr_eq : (Nat.chineseRemainder hcop (y % accMod) ri).val % (accMod * q) = y % (accMod * q) :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
            ⟨(Nat.chineseRemainder hcop _ _).property.1.trans (Nat.mod_modEq y accMod),
             (Nat.chineseRemainder hcop _ _).property.2.trans (hri_mod ▸ Nat.mod_modEq y q)⟩
        rw [List.map_cons, List.nodup_cons] at hnodup; rw [hcr_eq]
        exact pohligHellmanCRT_complete solvePrime hord hy_eq rest (accMod * q) (Nat.mul_pos hacc (pow_pos hℓ.pos a))
          (by rw [mul_assoc]; exact hm) ((Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hcop_all).mul_left
            (coprime_pow_prod hℓ (fun pa hpa => (hrest_p pa (List.mem_cons_of_mem _ hpa)).1) hnodup.1))
          (fun pa hpa => hrest_p pa (List.mem_cons_of_mem _ hpa)) hnodup.2 (fun pa hpa => horacle pa (List.mem_cons_of_mem _ hpa))

theorem pohligHellmanFull_spec [DecidableEq E] (solvePrime : ℕ → E → E → Option ℕ)
    (pps : List (ℕ × ℕ)) (P Q : E) (hprime : ∀ pa ∈ pps, pa.1.Prime ∧ 0 < pa.2)
    (hnodup : (pps.map Prod.fst).Nodup) (hord : addOrderOf P = (pps.map fun pa => pa.1 ^ pa.2).prod)
    (horacle : ∀ pa ∈ pps, PrimeOracleSpec (solvePrime pa.1) pa.1 (((pps.map fun pa => pa.1 ^ pa.2).prod / pa.1) • P)) :
    match pohligHellmanFull solvePrime pps P Q with
    | some x => x < addOrderOf P ∧ x • P = Q ∧ ∀ y : ℕ, y • P = Q → x ≤ y | none => ∀ y : ℕ, y • P ≠ Q := by
  have hm_pos : 0 < (pps.map fun pa => pa.1 ^ pa.2).prod := prod_pos_of_pos _ fun _ hx => by
    rcases List.mem_map.mp hx with ⟨pa, hpa, rfl⟩; exact pow_pos (hprime pa hpa).1.pos _
  cases hres : pohligHellmanFull solvePrime pps P Q with
  | some x =>
    unfold pohligHellmanFull at hres; dsimp only at hres; split_ifs at hres with hkill
    cases hcrt : pohligHellmanCRT solvePrime _ P Q pps 0 1 with
    | none => rw [hcrt] at hres; cases hres
    | some r =>
      rw [hcrt] at hres; dsimp only at hres; split_ifs at hres with hg; cases hres
      exact ⟨hord.symm ▸ hg.1, hg.2, fun y hy => (nsmul_eq_mod_addOrderOf (hord.symm ▸ hg.1) (hg.2.trans hy.symm)) ▸ Nat.mod_le y _⟩
  | none =>
    intro y hy; unfold pohligHellmanFull at hres; dsimp only at hres
    have hkill : (pps.map fun pa => pa.1 ^ pa.2).prod • Q = 0 := by
      rw [← hy, ← mul_nsmul, mul_comm, mul_nsmul, ← hord, addOrderOf_nsmul_eq_zero, nsmul_zero]
    rw [if_neg (not_not.mpr hkill)] at hres
    have hc := pohligHellmanCRT_complete solvePrime hord hy pps 1 Nat.one_pos (by simp) (Nat.coprime_one_left _) hprime hnodup horacle
    simp only [Nat.mod_one] at hc; rw [hc] at hres; dsimp only at hres
    rw [if_pos ⟨Nat.mod_lt y hm_pos, by rw [← hy, ← hord, mod_addOrderOf_nsmul]⟩] at hres; cases hres

/-! ### 4. Small-prime direct scan and prime-size dichotomy -/

def smallPrimeScanLoop [DecidableEq E] (P Q : E) : ℕ → ℕ → E → Option ℕ
  | 0, _, _ => none
  | rem + 1, idx, cur => if cur = Q then some idx else smallPrimeScanLoop P Q rem (idx + 1) (cur + P)

def smallPrimeScan [DecidableEq E] (ℓ : ℕ) (P Q : E) : Option ℕ := smallPrimeScanLoop P Q ℓ 0 0

private lemma smallPrimeScanLoop_spec [DecidableEq E] (P Q : E) :
    ∀ rem idx, match smallPrimeScanLoop P Q rem idx (idx • P) with
      | some x => idx ≤ x ∧ x < idx + rem ∧ x • P = Q | none => ∀ x, idx ≤ x → x < idx + rem → x • P ≠ Q
  | 0, _ => fun _ h1 h2 => by omega
  | rem + 1, idx => by
      simp only [smallPrimeScanLoop]; split_ifs with hEq
      · exact ⟨le_rfl, by omega, hEq⟩
      · rw [show idx • P + P = (idx + 1) • P by rw [add_nsmul, one_nsmul]]
        have ih := smallPrimeScanLoop_spec P Q rem (idx + 1)
        cases hcall : smallPrimeScanLoop P Q rem (idx + 1) ((idx + 1) • P) with
        | some x => rw [hcall] at ih; exact ⟨by omega, by omega, ih.2.2⟩
        | none => rw [hcall] at ih; exact fun x h1 h2 hx => if hxi : x = idx then hEq (hxi ▸ hx) else ih x (by omega) (by omega) hx

theorem smallPrimeScan_spec [DecidableEq E] {ℓ : ℕ} (hℓ : 0 < ℓ) {P : E} (hord : addOrderOf P = ℓ) :
    PrimeOracleSpec (smallPrimeScan ℓ) ℓ P := by
  intro Q; have h := smallPrimeScanLoop_spec P Q ℓ 0; simp only [zero_nsmul, zero_add] at h; unfold smallPrimeScan
  cases hcall : smallPrimeScanLoop P Q ℓ 0 0 with
  | some x => rw [hcall] at h; exact ⟨h.2.1, h.2.2⟩
  | none => rw [hcall] at h; exact fun c hc => h (c % ℓ) (Nat.zero_le _) (Nat.mod_lt c hℓ) (by rw [← hc, ← hord, mod_addOrderOf_nsmul])

theorem smallPrimeScan_bound {ℓ q : ℕ} (h : (Nat.clog 2 ℓ) ^ 2 ≤ Nat.clog 2 q) : ℓ ≤ 2 ^ Nat.sqrt (Nat.clog 2 q) :=
  (Nat.le_pow_clog (by decide : 1 < 2) ℓ).trans (Nat.pow_le_pow_right (by decide) (Nat.le_sqrt.mpr (by simpa [sq] using h)))

theorem prime_size_dichotomy (ℓ q : ℕ) : ℓ ≤ 2 ^ Nat.sqrt (Nat.clog 2 q) ∨ Nat.clog 2 q ≤ (Nat.clog 2 ℓ) ^ 2 :=
  if h : (Nat.clog 2 ℓ) ^ 2 ≤ Nat.clog 2 q then Or.inl (smallPrimeScan_bound h) else Or.inr (by omega)

end LHalf2.PrimeOrderReduce
