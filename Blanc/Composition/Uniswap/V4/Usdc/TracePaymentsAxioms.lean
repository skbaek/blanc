import Blanc.Composition.Uniswap.V4.Usdc.TracePayments
import AxiomAudit

/-! # Axiom audit for TracePayments -/

#expect_axioms Blanc.V4.Usdc.Trace.Live.pays [propext, Classical.choice, Quot.sound]
