import Blanc.Composition.Uniswap.V4.Usdc.TraceUsable
import AxiomAudit

/-! # Axiom audit for USDC TraceUsable -/

#expect_axioms Blanc.V4.Usdc.Trace.Usable.kept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Usable.supply [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Usable.balance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Usable.mapping [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Usable.store [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Usable.transfer [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Usable.delegated [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Usable.burn [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Usable.mint [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Usable.flag [propext, Classical.choice, Quot.sound]
