import Blanc.Composition.Uniswap.V4.Usdc.TraceLocal
import AxiomAudit

/-! # Axiom audit for USDC TraceLocal -/

#expect_axioms Blanc.V4.Usdc.Trace.Usable.localOpen [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Usable.localFrame [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Usable.signedCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Usable.payment [propext, Classical.choice, Quot.sound]
