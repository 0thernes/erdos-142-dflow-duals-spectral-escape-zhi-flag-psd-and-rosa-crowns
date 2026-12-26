/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/

import Wave9Crowns
import Solution

/-!
# Comprehensive Axiom Audit (`VerifyAxioms.lean`)

Prints exact axioms for every headline theorem across `Solution.lean` and all five
Wave-9 zero-Mathlib pillars, verifying strict containment in `[propext, Classical.choice, Quot.sound]`
(ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms).
-/

#print axioms Wave9CrownsChallenge.dflow_all_k_upper_sandwich
#print axioms Wave9CrownsChallenge.dflow_beta3_cantor_plateau_exact
#print axioms Wave9CrownsChallenge.dflow_beta3_D9_exact_and_allN
#print axioms Wave9CrownsChallenge.dflow_beta4_plateau_and_D4_drop
#print axioms Wave9CrownsChallenge.correlated_tribonacci_escapes_rectangular_B2_to_4
#print axioms Wave9CrownsChallenge.all_power_baseB_widthW_locality_barrier
#print axioms Wave9CrownsChallenge.geometric_grid_scale_transfer
#print axioms Wave9CrownsChallenge.zhi_asymmetric_energy_and_popular_sum_crowns
#print axioms Wave9CrownsChallenge.cholesky_psd_and_all_group_goodman_schur
#print axioms Wave9CrownsChallenge.korsky_harmonic_transfer_and_exact_table
#print axioms Wave9CrownsChallenge.rosa_mixed_vdw_equivalence_and_W3_W4
#print axioms Wave9CrownsChallenge.rainbow_all_ks_and_erdos160_separation

#print axioms Wave9Crowns.dflow_periodic_lower_sandwich
#print axioms Wave9Crowns.orbit_direction_dflow_transfer
#print axioms Wave9Crowns.alteration_dflow_transfer
#print axioms Wave9Crowns.BFDualCert.periodic_density_bound
#print axioms Wave9Crowns.BFDualCert.rk_linear_upper_bound
#print axioms Wave9Crowns.collatz_wielandt_total_mass_sandwich
#print axioms Wave9Crowns.popular_weighted_collision_energy_bound
#print axioms Wave9Crowns.zhi_asymmetric_strict_separation_z11
#print axioms Wave9Crowns.flag_psd_3color_quadratic_bound
#print axioms Wave9Crowns.inv_maps_3ap_to_harmonic
#print axioms Wave9Crowns.geom3ap_free_from_3ap_free_exponents
#print axioms Wave9Crowns.r_harm_exact_table_6_to_25
#print axioms Wave9Crowns.chromatic_pigeonhole_lower
#print axioms Wave9Crowns.chromatic_subadditive
#print axioms Wave9Crowns.chromatic_3ap_exact_jump_8_to_9
#print axioms Wave9Crowns.rainbow_s3_iff_pair_unions_free
#print axioms Wave9Crowns.erdos160_rainbow_double_lower
#print axioms Wave9Crowns.neg_control_cantor9_not_D9_safe
#print axioms Wave9Crowns.neg_control_k4_mod12_not_D4_safe
#print axioms Wave9Crowns.neg_control_tribonacci_overshoot_fails
#print axioms Wave9Crowns.nonvacuity_all_power_barrier_B2_w2_d3
#print axioms Wave9Crowns.neg_control_harm12_fails_at_15
#print axioms Wave9Crowns.nonvacuity_S3_nonabelian_and_goodman
#print axioms Wave9Crowns.neg_control_chi4_13_not_rainbow
