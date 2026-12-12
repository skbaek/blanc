import Blanc.Composition.Uniswap.V4.Usdc.TraceSpine
import AxiomAudit

/-! # Axiom audit for USDC TraceSpine -/

#expect_axioms Blanc.V4.Usdc.Trace.reads_proxy [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.movements [propext, Classical.choice, Quot.sound]
