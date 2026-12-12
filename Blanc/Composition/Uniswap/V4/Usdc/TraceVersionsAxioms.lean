import Blanc.Composition.Uniswap.V4.Usdc.TraceVersions
import AxiomAudit

/-! # Axiom audit for USDC TraceVersions -/

#expect_axioms Blanc.V4.Usdc.Trace.noStrings [propext, Classical.choice, Quot.sound]
