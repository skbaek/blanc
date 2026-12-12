import Blanc.Composition.Uniswap.V4.Usdc.TraceUse
import AxiomAudit

/-! # Axiom audit for USDC TraceUse -/

#expect_axioms Blanc.V4.Usdc.Trace.During.childAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.During.store [propext, Classical.choice, Quot.sound]
