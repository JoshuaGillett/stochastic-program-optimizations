import Interactions.Merge
import Interactions.Example
import Interactions.Converse
import Interactions.Paths
import Interactions.PathCriterion
import Interactions.SchemeExample
import Interactions.CompletenessExample

/-!
# Axiom audit

`#print axioms` for the main statements. The expected output lists only the standard axioms
`propext`, `Classical.choice`, `Quot.sound` (or a subset).
-/

#print axioms Interactions.sum_powerset_mobius
#print axioms Interactions.sub_empty_eq_sum_mobius
#print axioms Interactions.mobius_eq_zero_of_insert_eq
#print axioms Interactions.F_eq_sum_fhat
#print axioms Interactions.F_sub_empty_eq_sum_fhat
#print axioms Interactions.fhat_eq_zero_of_insert_eq
#print axioms Interactions.F_insert_child
#print axioms Interactions.F_insert_parent
#print axioms Interactions.fhat_eq_zero_of_leaf
#print axioms Interactions.Example.fhat_one
#print axioms Interactions.Example.fhat_two
#print axioms Interactions.Example.fhat_pair
#print axioms Interactions.Example.F_one
#print axioms Interactions.Example.F_two
#print axioms Interactions.Example.F_pair
#print axioms Interactions.classes_lt_of_ssubset
#print axioms Interactions.F_unanimity
#print axioms Interactions.fhat_unanimity_pos
#print axioms Interactions.exists_fhat_unanimity_ne_zero
#print axioms Interactions.exists_fhat_ne_zero_iff
#print axioms Interactions.fhat_sum
#print axioms Interactions.fhat_eq_zero_of_paths
#print axioms Interactions.exists_fhat_ne_zero_iff_paths
#print axioms Interactions.run_eq_run_root
#print axioms Interactions.decompose
#print axioms Interactions.soundness_tape
#print axioms Interactions.sum_tape_run_eq_wp
#print axioms Interactions.value_eq_wp
#print axioms Interactions.soundness
#print axioms Interactions.soundness_of_not_InH
#print axioms Interactions.SchemeExample.chain_interaction_one
#print axioms Interactions.SchemeExample.chain_not_supported_two
#print axioms Interactions.SchemeExample.chain_supported_pair
#print axioms Interactions.SchemeExample.dead_interaction
#print axioms Interactions.mobius_union
#print axioms Interactions.mobius_wrun
#print axioms Interactions.run_eq_offrun
#print axioms Interactions.run_eq_wrun
#print axioms Interactions.sum_tape_eq_sum_bits
#print axioms Interactions.completeness_tape
#print axioms Interactions.completeness
#print axioms Interactions.supported_iff_exists
#print axioms Interactions.SchemeExample.chain_complete_pair
#print axioms Interactions.SchemeExample.routed_complete
#print axioms Interactions.SchemeExample.ex68_complete
#print axioms Interactions.SchemeExample.chain_complete_two
