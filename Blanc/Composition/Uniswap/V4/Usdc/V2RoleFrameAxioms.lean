import Blanc.Composition.Uniswap.V4.Usdc.V2RoleFrame
import Blanc.Composition.Uniswap.V4.Usdc.V2Rescue
import AxiomAudit

/-! Exact dependencies of prefix store checks, role frames and rescue calls. -/

#expect_axioms Blanc.Lift.Keys.SFunc.RunPrefix.keys_of_tree [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Keys.SFunc.RunSpine.keys_of_tree [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.BinaryDispatch.Search.keys [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.BinaryDispatch.Search.noStores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.BinaryDispatch.Search.localOps [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.localKeeps [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.AdminFrame.ledger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.AdminFrame.allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v2Roles [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v21Roles [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22Roles [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.frameHashSeen [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RoleFrame.admin [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RoleFrame.kinds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v2Rescue_noStores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v21Rescue_noStores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22Rescue_noStores [propext, Classical.choice, Quot.sound]
