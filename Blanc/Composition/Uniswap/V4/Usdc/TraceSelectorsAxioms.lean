import Blanc.Composition.Uniswap.V4.Usdc.TraceSelectors
import AxiomAudit

/-! # Axiom audit for USDC TraceSelectors -/

#expect_axioms Blanc.V4.Usdc.Trace.manager_selectors [propext, Classical.choice, Quot.sound]
