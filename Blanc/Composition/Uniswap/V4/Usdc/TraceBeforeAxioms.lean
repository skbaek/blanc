import Blanc.Composition.Uniswap.V4.Usdc.TraceBefore
import AxiomAudit

/-! # Axiom audit for USDC up to an arbitrary outside call -/

#expect_axioms Blanc.V4.Usdc.Trace.Live.before [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Live.toCall [propext, Classical.choice, Quot.sound]
