import Blanc.Composition.Uniswap.V4.Usdc.TraceProxyBody
import AxiomAudit

/-! # Axiom audit for TraceProxyBody -/

#expect_axioms Blanc.V4.Usdc.Trace.ProxyAttempt.keeps [propext, Classical.choice, Quot.sound]
