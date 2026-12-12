import Blanc.Composition.Uniswap.V4.Usdc.TraceRecorded
import AxiomAudit

/-! # Axiom audit for USDC TraceRecorded -/

#expect_axioms Blanc.V4.Usdc.Trace.Stored.covered [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Stored.settled [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Tracks.recorded [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Tracks.earlier [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Reading.initial [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Reading.block [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Reading.after [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Reading.before [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Reading.now [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Reading.landing [propext, Classical.choice, Quot.sound]
