import Blanc.Composition.Uniswap.V4.Usdc.TraceLiveCalls
import AxiomAudit

/-! # Axiom audit for USDC TraceLiveCalls -/

#expect_axioms Blanc.V4.Usdc.Trace.Live.returned [propext, Classical.choice, Quot.sound]
