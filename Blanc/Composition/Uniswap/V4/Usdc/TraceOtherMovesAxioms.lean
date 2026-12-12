import Blanc.Composition.Uniswap.V4.Usdc.TraceOtherMoves
import AxiomAudit

/-! # Axiom audit for USDC TraceOtherMoves -/

#expect_axioms Blanc.V4.Usdc.Trace.adminMoves [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.approvalMoves [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.cancelMoves [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.grantMoves [propext, Classical.choice, Quot.sound]
