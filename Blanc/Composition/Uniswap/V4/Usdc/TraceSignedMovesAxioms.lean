import Blanc.Composition.Uniswap.V4.Usdc.TraceSignedMoves
import AxiomAudit

/-! # Axiom audit for USDC TraceSignedMoves -/

#expect_axioms Blanc.V4.Usdc.Trace.signed_moves [propext, Classical.choice, Quot.sound]
