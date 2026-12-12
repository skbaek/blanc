import Blanc.Composition.Uniswap.V4.Usdc.TraceRootCodes
import AxiomAudit

/-! # Axiom audit for USDC root code persistence -/

#expect_axioms Blanc.V4.Usdc.Trace.RootCodes.current [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.CodeState.block [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.CodeState.of_read [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.CodeState.now [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.RootCodes.afterBlock [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.CodeState.landing [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.RootCodes.landing [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.RootCodes.next [propext, Classical.choice, Quot.sound]
