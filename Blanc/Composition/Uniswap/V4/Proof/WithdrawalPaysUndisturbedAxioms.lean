import Blanc.Composition.Uniswap.V4.Proof.WithdrawalPaysUndisturbed
import AxiomAudit

/-! # Axiom audit for no liquidity call on the position before the withdrawal's removal -/

-- What code did: the two contracts' own calls, or inside an outside call; kept within tried.
#expect_axioms Blanc.V4.Proof.mem_callsAmong_of_mem [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mem_ownCalls_or_outside [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.outside_did_keeping [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.outside_executionDid_attempt [propext, Classical.choice, Quot.sound]
-- The salt carry inside the attempt's outside calls.
#expect_axioms Blanc.V4.Proof.outsideCrossS [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.attempt_outside_noSalt [propext, Classical.choice, Quot.sound]
-- The two contracts' own liquidity calls.
#expect_axioms Blanc.V4.Proof.posmSent_runsPosm [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.execution_frameFacts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.liquidityCall_in_tx_is_removal [propext, Classical.choice, Quot.sound]
-- `Undisturbed` up to the removal's first place.
#expect_axioms Blanc.V4.Proof.undisturbed_before_removal [propext, Classical.choice, Quot.sound]
