import Blanc.Composition.Uniswap.V4.Usdc.TraceAllowanceKeys
import AxiomAudit

/-! # Axiom audit for USDC manager allowance separation -/

#expect_axioms Blanc.V4.Usdc.Trace.allowance_plain [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.allowance_smallMapping [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.allowance_nested_pre_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.allowance_nested_ne [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.allowance_identifies [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.adminAllowanceSpared [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.approvalAllowanceSpared [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.signedAllowanceSpared [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.grantAllowanceSpared [propext, Classical.choice, Quot.sound]
