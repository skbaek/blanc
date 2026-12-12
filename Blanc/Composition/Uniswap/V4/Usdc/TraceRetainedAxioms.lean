import Blanc.Composition.Uniswap.V4.Usdc.TraceRetained
import AxiomAudit

/-! # Axiom audit for retained USDC effects -/

#expect_axioms Blanc.V4.Usdc.Trace.Live.retained [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Live.effects [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Live.keepsEffects [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.OpenSite.noLostSuccess [propext, Classical.choice, Quot.sound]
