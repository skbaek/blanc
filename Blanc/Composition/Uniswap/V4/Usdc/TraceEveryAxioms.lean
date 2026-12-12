import Blanc.Composition.Uniswap.V4.Usdc.TraceEvery
import AxiomAudit

/-! # Axiom audit for USDC TraceEvery -/

#expect_axioms Blanc.V4.Usdc.Trace.Following.childAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Following.call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Routed.done [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Following.each [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Routed.callKeeps [propext, Classical.choice, Quot.sound]
