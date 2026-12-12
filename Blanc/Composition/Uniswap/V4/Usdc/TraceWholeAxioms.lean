import Blanc.Composition.Uniswap.V4.Usdc.TraceWhole
import AxiomAudit

/-! # Axiom audit for USDC TraceWhole -/

#expect_axioms Blanc.V4.Usdc.Trace.Kept.childReady [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Kept.carry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Kept.covered [propext, Classical.choice, Quot.sound]
