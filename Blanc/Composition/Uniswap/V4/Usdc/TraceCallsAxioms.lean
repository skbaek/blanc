import Blanc.Composition.Uniswap.V4.Usdc.TraceCalls
import AxiomAudit

/-! # Axiom audit for USDC TraceCalls -/

#expect_axioms Blanc.V4.Usdc.Trace.During.atCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.During.calls [propext, Classical.choice, Quot.sound]
