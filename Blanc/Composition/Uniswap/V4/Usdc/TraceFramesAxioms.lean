import Blanc.Composition.Uniswap.V4.Usdc.TraceFrames
import AxiomAudit

/-! # Axiom audit for USDC TraceFrames -/

#expect_axioms Blanc.V4.Usdc.Trace.LedgerKey.bound [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Covered.of_keys [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.local_covered [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.plain [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.mapping [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.admin [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.nested_ne [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.approval [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.signed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.adminSpared [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.approvalSpared [propext, Classical.choice, Quot.sound]
