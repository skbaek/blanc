import Blanc.Composition.Uniswap.V4.Usdc.TraceAfterRead
import AxiomAudit

/-! # Axiom audit for TraceAfterRead -/

#expect_axioms Blanc.V4.Usdc.Trace.Reading.available [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Live.available [propext, Classical.choice, Quot.sound]
