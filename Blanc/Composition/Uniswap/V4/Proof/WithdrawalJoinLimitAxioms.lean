import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinLimit
import AxiomAudit

/-! # Axiom audit for the token's limit where the withdrawal starts -/

#expect_axioms Blanc.V4.Lp.mem_ownCalls_of_mem [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.ownCalls_sub_of_ours [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.mem_keeping_of_ours [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.CallAt.member [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.modifyCalldata_selector [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.removal_mem_liquidityCallsIn [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.balance_lt_of_belowLimit [propext, Classical.choice, Quot.sound]
