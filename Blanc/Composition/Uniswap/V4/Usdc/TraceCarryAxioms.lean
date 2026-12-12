import Blanc.Composition.Uniswap.V4.Usdc.TraceCarry
import AxiomAudit

/-! # Axiom audit for USDC TraceCarry -/

#expect_axioms Blanc.V4.Usdc.Trace.ready_iff [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Kept.child [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Kept.implementation [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Kept.stores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.readyRules [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Kept.ready [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.Trace.Kept.localCase [propext, Classical.choice, Quot.sound]
