import LHalf2.Theorem11

/-!
# Top-Level Type & Axiom Audit (`LHalf2.Audit`)

Verifies exact theorem types and confirms every top-level theorem in `LHalf2.Theorem11`
depends exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

#check @LHalf2.Theorem11.lemma_2_1_rate_two
#check @LHalf2.Theorem11.lemma_2_1_exact_sum_tm0
#check @LHalf2.Theorem11.lemma_16_1_minkowski_basis
#check @LHalf2.Theorem11.section_21_probe_recovers_x
#check @LHalf2.Theorem11.prop_6_1_common_denom_doubling
#check @LHalf2.Theorem11.lemma_8_1_monic_trace_select
#check @LHalf2.Theorem11.lemma_23_1_four_factor_root_free
#check @LHalf2.Theorem11.section_20_theta_factorization
#check @LHalf2.Theorem11.section_20_theta_vanishes_on_lattice
#check @LHalf2.Theorem11.section_22_factored_order_correctPair
#check @LHalf2.Theorem11.theorem_1_1_prime_order_LHalf2
#check @LHalf2.Theorem11.corollary_1_2_factored_order_LHalf2

#print axioms LHalf2.Theorem11.lemma_2_1_rate_two
#print axioms LHalf2.Theorem11.lemma_2_1_exact_sum_tm0
#print axioms LHalf2.Theorem11.lemma_16_1_minkowski_basis
#print axioms LHalf2.Theorem11.section_21_probe_recovers_x
#print axioms LHalf2.Theorem11.prop_6_1_common_denom_doubling
#print axioms LHalf2.Theorem11.lemma_8_1_monic_trace_select
#print axioms LHalf2.Theorem11.lemma_23_1_four_factor_root_free
#print axioms LHalf2.Theorem11.section_20_theta_factorization
#print axioms LHalf2.Theorem11.section_20_theta_vanishes_on_lattice
#print axioms LHalf2.Theorem11.section_22_factored_order_correctPair
#print axioms LHalf2.Theorem11.theorem_1_1_prime_order_LHalf2
#print axioms LHalf2.Theorem11.corollary_1_2_factored_order_LHalf2
