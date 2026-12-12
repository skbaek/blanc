import Blanc.Composition.Uniswap.V4.Usdc.TraceForward
import AxiomAudit

/-! # Axiom audit for USDC TraceForward -/

#expect_axioms Blanc.V4.Usdc.Trace.Input.forward [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Input.allowed [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.call_spawn_transfersValue [propext, Classical.choice, Quot.sound]
