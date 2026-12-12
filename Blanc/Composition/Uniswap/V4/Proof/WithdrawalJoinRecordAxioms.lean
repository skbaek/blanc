import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinRecord
import AxiomAudit

/-! # Axiom audit for the record as read, the token's reads and the block's top-level calls -/

#expect_axioms Blanc.V4.Lp.position_eq_of_recordAsRead [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.tokenLayout_of_coded [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.rootsOK_of_landing [propext, Classical.choice, Quot.sound]
