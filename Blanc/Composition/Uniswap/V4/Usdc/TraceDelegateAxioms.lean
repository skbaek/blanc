import Blanc.Composition.Uniswap.V4.Usdc.TraceDelegate
import AxiomAudit

/-! # Axiom audit for TraceDelegate -/

#expect_axioms Blanc.V4.Usdc.Trace.ProxyAttempt.delegate [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.ProxyAttempt.following [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.ProxyAttempt.ran [propext, Classical.choice, Quot.sound]
