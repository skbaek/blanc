import Blanc.Composition.Uniswap.V4.Usdc.TracePause
import AxiomAudit

/-! # Axiom audit for USDC TracePause -/

#expect_axioms Blanc.V4.Usdc.Trace.unpause [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.replacePauser [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.noPauseCall [propext, Classical.choice, Quot.sound]
