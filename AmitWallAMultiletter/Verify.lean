/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitWallAMultiletter

/-!
# Axiom Audit (99 Explicitly Written Public Theorems and Lemmas, Including All 16 Compared Theorems)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

#print axioms AmitWallAMultiletter.P_prob_anti_left
#print axioms AmitWallAMultiletter.P_prob_mono_right
#print axioms AmitWallAMultiletter.P_prob_nonneg
#print axioms AmitWallAMultiletter.P_prob_odd_lower
#print axioms AmitWallAMultiletter.P_prob_of_gt
#print axioms AmitWallAMultiletter.P_prob_of_le
#print axioms AmitWallAMultiletter.P_prob_rec
#print axioms AmitWallAMultiletter.P_prob_succ_both
#print axioms AmitWallAMultiletter.P_prob_succ_left
#print axioms AmitWallAMultiletter.P_prob_two_lower
#print axioms AmitWallAMultiletter.P_prob_zero
#print axioms AmitWallAMultiletter.burnside_abelian_pGroup
#print axioms AmitWallAMultiletter.class3_comm3_shift
#print axioms AmitWallAMultiletter.class3_comm_gamma3_left
#print axioms AmitWallAMultiletter.class3_comm_mul_left
#print axioms AmitWallAMultiletter.class3_comm_mul_right
#print axioms AmitWallAMultiletter.class3_comm_shift_right
#print axioms AmitWallAMultiletter.class3_gamma2_comm
#print axioms AmitWallAMultiletter.class3_gamma3_central
#print axioms AmitWallAMultiletter.comm3_mem_g3
#print axioms AmitWallAMultiletter.commSub_map_le
#print axioms AmitWallAMultiletter.comm_mem_g2
#print axioms AmitWallAMultiletter.comm_mem_g3
#print axioms AmitWallAMultiletter.comm_mem_g3_right
#print axioms AmitWallAMultiletter.comm_mem_g4
#print axioms AmitWallAMultiletter.comm_mem_gamma2_of_list
#print axioms AmitWallAMultiletter.comm_mul_left_exact
#print axioms AmitWallAMultiletter.comm_mul_right_exact
#print axioms AmitWallAMultiletter.comm_one_left
#print axioms AmitWallAMultiletter.comm_one_right
#print axioms AmitWallAMultiletter.comm_self_eq_one
#print axioms AmitWallAMultiletter.comm_swap
#print axioms AmitWallAMultiletter.corollary_W0_3
#print axioms AmitWallAMultiletter.corollary_W1_1
#print axioms AmitWallAMultiletter.eval_triple_shift
#print axioms AmitWallAMultiletter.exists_maxRank_attained
#print axioms AmitWallAMultiletter.finite_D1
#print axioms AmitWallAMultiletter.finite_V1
#print axioms AmitWallAMultiletter.finite_VQuot
#print axioms AmitWallAMultiletter.finite_W1
#print axioms AmitWallAMultiletter.finite_WQuot
#print axioms AmitWallAMultiletter.finite_addWQuot
#print axioms AmitWallAMultiletter.finrank_W1_le_choose_two
#print axioms AmitWallAMultiletter.finrank_iSup_le_sum
#print axioms AmitWallAMultiletter.finrank_range_le_maxRank
#print axioms AmitWallAMultiletter.gamma1Map_eval
#print axioms AmitWallAMultiletter.gamma1Map_spanning
#print axioms AmitWallAMultiletter.gamma2_eq_commutator
#print axioms AmitWallAMultiletter.gamma2_is_normal
#print axioms AmitWallAMultiletter.gamma3_is_normal
#print axioms AmitWallAMultiletter.gamma3_le_gamma2
#print axioms AmitWallAMultiletter.gamma4_is_normal
#print axioms AmitWallAMultiletter.gamma4_le_gamma3
#print axioms AmitWallAMultiletter.hall_witt
#print axioms AmitWallAMultiletter.lemma_N0_1_aut
#print axioms AmitWallAMultiletter.lemma_N0_1_mod_gamma4
#print axioms AmitWallAMultiletter.lemma_N0_2
#print axioms AmitWallAMultiletter.lemma_N0_3_invariance
#print axioms AmitWallAMultiletter.lemma_N0_4
#print axioms AmitWallAMultiletter.lemma_W0_1
#print axioms AmitWallAMultiletter.lemma_W3_0
#print axioms AmitWallAMultiletter.map_comm
#print axioms AmitWallAMultiletter.map_comm3
#print axioms AmitWallAMultiletter.map_mem_gamma2
#print axioms AmitWallAMultiletter.map_mem_gamma3
#print axioms AmitWallAMultiletter.map_mem_gamma4
#print axioms AmitWallAMultiletter.natCard_domain_eq_range_mul_ker
#print axioms AmitWallAMultiletter.natCard_eq_pow_finrank
#print axioms AmitWallAMultiletter.natCard_fibre_mulHom
#print axioms AmitWallAMultiletter.natCard_fin_succ_split
#print axioms AmitWallAMultiletter.natCard_pos_of_nonempty
#print axioms AmitWallAMultiletter.natCard_preimage_addHom
#print axioms AmitWallAMultiletter.natCard_preimage_mulHom
#print axioms AmitWallAMultiletter.prob_preimage_linearMap
#print axioms AmitWallAMultiletter.quad_f2_zero_count
#print axioms AmitWallAMultiletter.quotΓ_spanning
#print axioms AmitWallAMultiletter.quotΓ_sup_eq_top_iff
#print axioms AmitWallAMultiletter.rhoG_eq_rho_gamma1
#print axioms AmitWallAMultiletter.rho_cond_first
#print axioms AmitWallAMultiletter.rho_ge_P_prob_hCodim
#print axioms AmitWallAMultiletter.rho_mono_t
#print axioms AmitWallAMultiletter.rho_nonneg
#print axioms AmitWallAMultiletter.rho_pos_iff_exists
#print axioms AmitWallAMultiletter.rho_zero_finrank
#print axioms AmitWallAMultiletter.rho_zero_t
#print axioms AmitWallAMultiletter.theorem_T1_cor_W3_1
#print axioms AmitWallAMultiletter.theorem_T2_cor_W2_1
#print axioms AmitWallAMultiletter.theorem_W0_2
#print axioms AmitWallAMultiletter.theorem_W1
#print axioms AmitWallAMultiletter.theorem_W2
#print axioms AmitWallAMultiletter.theorem_W3
#print axioms AmitWallAMultiletter.theorem_W3_sharp
#print axioms AmitWallAMultiletter.toD1_surj
#print axioms AmitWallAMultiletter.toV1_surj
#print axioms AmitWallAMultiletter.toW1_surj
#print axioms AmitWallAMultiletter.triple_mem_gamma3
#print axioms AmitWallAMultiletter.unitPairs_depends_on_letter
#print axioms AmitWallAMultiletter.unitPairs_depends_on_residual
#print axioms AmitWallAMultiletter.vec_span_prob
