import Blanc.Composition.Uniswap.V4.Usdc.TraceReturned
import AxiomAudit

/-! # Axiom audit for USDC TraceReturned -/

#expect_axioms Blanc.V4.Usdc.Trace.Returned.rollback [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Returned.restore [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Returned.rules [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Returned.following [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Returned.keeps [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Returned.usableEnd [propext, Classical.choice, Quot.sound]
