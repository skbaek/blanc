import Blanc.Composition.Uniswap.V4.Usdc.TraceAccounting
import AxiomAudit

/-! # Axiom audit for USDC TraceAccounting -/

#expect_axioms Blanc.V4.Usdc.Trace.signedCovered [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.classify [propext, Classical.choice, Quot.sound]
