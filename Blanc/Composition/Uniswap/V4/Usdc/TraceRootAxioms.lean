import Blanc.Composition.Uniswap.V4.Usdc.TraceRoot
import AxiomAudit

/-! # Axiom audit for USDC TraceRoot -/

#expect_axioms Blanc.V4.Usdc.Trace.During.both [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Current.coded [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Current.entry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Current.routed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Current.enters [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Current.during [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Current.rules [propext, Classical.choice, Quot.sound]
