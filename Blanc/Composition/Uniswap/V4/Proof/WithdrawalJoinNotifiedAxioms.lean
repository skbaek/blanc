import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinNotified
import AxiomAudit

/-! # Axiom audit for the books at a place reached in the withdrawal's transaction -/

#expect_axioms Blanc.V4.reachedOutside_append [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.joinBooks_at_reached [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.joinBooks_at_reached_ether [propext, Classical.choice, Quot.sound]
