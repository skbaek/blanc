import Blanc.Composition.Uniswap.V4.Usdc.TraceVisited
import AxiomAudit

/-! # Axiom audit for USDC hash tracking in visited frames -/

#expect_axioms Blanc.V4.Usdc.Trace.Tracks.of_visit [propext, Classical.choice, Quot.sound]
