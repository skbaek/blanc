import Blanc.Composition.Uniswap.V4.Usdc.TraceInside
import AxiomAudit

/-! # Axiom audit for TraceInside -/

#expect_axioms Blanc.V4.Usdc.Trace.Live.keepsBody [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Live.keepsThrough [propext, Classical.choice, Quot.sound]
