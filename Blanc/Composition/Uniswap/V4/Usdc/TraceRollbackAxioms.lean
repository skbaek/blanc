import Blanc.Composition.Uniswap.V4.Usdc.TraceRollback
import AxiomAudit

/-! # Axiom audit for USDC storage on failure -/

#expect_axioms Blanc.V4.Usdc.Trace.OpenSite.reached [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Current.failure_restores [propext, Classical.choice, Quot.sound]
