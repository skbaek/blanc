import Blanc.Composition.Uniswap.V4.Usdc.TraceLivePrefix
import AxiomAudit

/-! # Axiom audit for USDC accounting up to an outside call -/

#expect_axioms Blanc.V4.Usdc.Trace.Routed.doneRules [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Live.prefixRules [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Live.prefix [propext, Classical.choice, Quot.sound]
