import Blanc.Composition.Uniswap.V4.Usdc.TraceAttempt
import AxiomAudit

/-! # Axiom audit for TraceAttempt -/

#expect_axioms Blanc.V4.Usdc.Trace.outside_managers [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Live.inside [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Live.atMember [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Live.below [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Live.readsApart [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Current.implementation [propext, Classical.choice, Quot.sound]
