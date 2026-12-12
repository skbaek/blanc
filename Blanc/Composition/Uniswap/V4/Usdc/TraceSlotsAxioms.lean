import Blanc.Composition.Uniswap.V4.Usdc.TraceSlots
import AxiomAudit

/-! # Axiom audit for V2.2 separation on the recorded trace -/

#expect_axioms Blanc.V4.Usdc.Trace.Tracks.seen [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Tracks.balance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.balance_mem [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.same [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.outside [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.balance_ne [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.balance_clear [propext, Classical.choice, Quot.sound]
