import Blanc.Composition.Uniswap.V4.Usdc.TraceAllowed
import AxiomAudit

/-! # Axiom audit for USDC TraceAllowed -/

#expect_axioms Blanc.V4.Usdc.Trace.Usable.Allowed.of_call [propext, Classical.choice, Quot.sound]
