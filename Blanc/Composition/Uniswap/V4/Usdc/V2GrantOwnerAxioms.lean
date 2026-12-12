import Blanc.Composition.Uniswap.V4.Usdc.V2GrantOwner
import AxiomAudit

/-! The allowance owner on every signed grant path. -/

#expect_axioms Blanc.Lift.BinaryDispatch.calldataStep_sound [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Guard.keepsAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Grant.v2 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Grant.v21 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Grant.v22 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Grant.identifies [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Grant.changed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Grant.mainnetOwner [propext, Classical.choice, Quot.sound]
