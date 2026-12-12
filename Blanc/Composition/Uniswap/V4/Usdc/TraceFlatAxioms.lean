import Blanc.Composition.Uniswap.V4.Usdc.TraceFlat
import AxiomAudit

/-! # Axiom audit for USDC TraceFlat -/

#expect_axioms Blanc.V4.Usdc.Trace.readsCovered [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.readsUsable [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Routed.coded [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Routed.flat [propext, Classical.choice, Quot.sound]
