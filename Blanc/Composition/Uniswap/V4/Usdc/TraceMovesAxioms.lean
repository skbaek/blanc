import Blanc.Composition.Uniswap.V4.Usdc.TraceMoves
import AxiomAudit

/-! # Axiom audit for USDC TraceMoves -/

#expect_axioms Blanc.V4.Usdc.Trace.moving [propext, Classical.choice, Quot.sound]
