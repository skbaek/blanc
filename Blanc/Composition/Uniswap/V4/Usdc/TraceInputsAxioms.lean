import Blanc.Composition.Uniswap.V4.Usdc.TraceInputs
import AxiomAudit

/-! # Axiom audit for USDC TraceInputs -/

#expect_axioms Blanc.V4.Usdc.Trace.Routed.direct [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Origin.child [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Listed.child [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Routed.directSpawn [propext, Classical.choice, Quot.sound]
