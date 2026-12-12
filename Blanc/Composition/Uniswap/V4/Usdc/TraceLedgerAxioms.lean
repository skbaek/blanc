import Blanc.Composition.Uniswap.V4.Usdc.TraceLedger
import AxiomAudit

/-! # Axiom audit for trace-restricted coverage under USDC V2.2 stores -/

#expect_axioms Blanc.V4.Usdc.Trace.from_creation [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Covered.balance_le [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Covered.bounds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.unchanged [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Covered.kept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.transfer [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.supply [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.flag [propext, Classical.choice, Quot.sound]
