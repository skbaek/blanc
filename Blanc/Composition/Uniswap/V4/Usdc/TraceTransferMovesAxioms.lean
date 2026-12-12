import Blanc.Composition.Uniswap.V4.Usdc.TraceTransferMoves
import AxiomAudit

/-! # Axiom audit for USDC TraceTransferMoves -/

#expect_axioms Blanc.V4.Usdc.Trace.Movement.site [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.balance_keeps_approval [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.balance_keeps_manager [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.transfer_moves [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.direct_moves [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.balance_allowance_ne [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.spend_moves [propext, Classical.choice, Quot.sound]
