import Blanc.Composition.Uniswap.V4.Usdc.TraceOther
import AxiomAudit

/-! # Axiom audit for USDC TraceOther -/

#expect_axioms Blanc.V4.Usdc.Trace.adminNoPause [propext, Classical.choice, Quot.sound]
