import Blanc.Composition.Uniswap.V4.Usdc.TraceAtProxy
import AxiomAudit

/-! # Axiom audit for TraceAtProxy -/

#expect_axioms Blanc.V4.Usdc.Trace.Live.keeps [propext, Classical.choice, Quot.sound]
