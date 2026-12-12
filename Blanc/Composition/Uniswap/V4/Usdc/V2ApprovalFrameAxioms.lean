import Blanc.Composition.Uniswap.V4.Usdc.V2ApprovalFrame
import AxiomAudit

/-! Exact dependencies of caller tracking and the three direct approval routes. -/

#expect_axioms Blanc.Lift.Keys.SFunc.RunPrefix.keys_of_treeWith [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.BinaryDispatch.Search.keysWith [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.BinaryDispatch.callerStep_sound [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.AllowancePath.identifies [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.AllowancePath.balance_ne [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v2DirectApproval [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v21DirectApproval [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22DirectApproval [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.DirectApproval.owner [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.AllowanceWrites.kinds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.AllowanceWrites.changed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.AllowanceWrites.ledger [propext, Classical.choice, Quot.sound]
