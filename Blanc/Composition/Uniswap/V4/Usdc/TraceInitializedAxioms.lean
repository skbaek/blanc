import Blanc.Composition.Uniswap.V4.Usdc.TraceInitialized
import AxiomAudit

/-! # Axiom audit for USDC TraceInitialized -/

#expect_axioms Blanc.V4.Usdc.Trace.noMigration [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.ordinary [propext, Classical.choice, Quot.sound]
