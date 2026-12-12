import Blanc.Composition.Uniswap.V4.Usdc.TraceWiring
import AxiomAudit

/-! # Axiom audit for USDC TraceWiring -/

#expect_axioms Blanc.V4.Usdc.Trace.stable [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Stable.keeps [propext, Classical.choice, Quot.sound]
