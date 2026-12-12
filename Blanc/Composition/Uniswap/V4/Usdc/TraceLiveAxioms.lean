import Blanc.Composition.Uniswap.V4.Usdc.TraceLive
import AxiomAudit

/-! # Axiom audit for USDC TraceLive -/

#expect_axioms Blanc.V4.Usdc.Trace.CodeState.checkpoint [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.noAdmin_of_callers [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Live.of_read [propext, Classical.choice, Quot.sound]
