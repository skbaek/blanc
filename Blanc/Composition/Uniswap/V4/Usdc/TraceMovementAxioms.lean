import Blanc.Composition.Uniswap.V4.Usdc.TraceMovement
import AxiomAudit

/-! # Axiom audit for USDC TraceMovement -/

#expect_axioms Blanc.V4.Usdc.Trace.Movement.at_call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Movement.neutral [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.key_of_change [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Movement.spared [propext, Classical.choice, Quot.sound]
