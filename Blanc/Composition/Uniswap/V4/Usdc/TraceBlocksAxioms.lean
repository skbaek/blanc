import Blanc.Composition.Uniswap.V4.Usdc.TraceBlocks
import AxiomAudit

/-! # Axiom audit for USDC TraceBlocks -/

#expect_axioms Blanc.V4.Usdc.Trace.Reading.rulesInBlock [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.keeps_roots [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Reading.keepsInBlock [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Live.keepsEarlier [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Live.rulesEarlier [propext, Classical.choice, Quot.sound]
