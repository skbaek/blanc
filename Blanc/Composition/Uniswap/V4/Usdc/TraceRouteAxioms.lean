import Blanc.Composition.Uniswap.V4.Usdc.TraceRoute
import AxiomAudit

/-! # Axiom audit for USDC TraceRoute -/

#expect_axioms Blanc.V4.Usdc.Trace.Codes.spine [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Codes.child [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.implementationWord [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.adminWord [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Routed.noDestruct [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Routed.childKind [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Routed.childRoute [propext, Classical.choice, Quot.sound]
