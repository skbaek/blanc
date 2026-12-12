import Blanc.Composition.Uniswap.V4.Usdc.TraceAvailable
import AxiomAudit

/-! # Axiom audit for USDC TraceAvailable -/

#expect_axioms Blanc.V4.Usdc.Trace.Kept.usable [propext, Classical.choice, Quot.sound]
