import Blanc.Composition.Uniswap.V4.Usdc.V1Roles
import AxiomAudit

/-! Exact checks for V1 role stores and their ledger effects. -/

#expect_axioms Blanc.Lift.cpsPre_exp [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.StoresToReturn.callNext [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.StoresToReturn.suffix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.storage_of_local_frame [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Local [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1DelegatesOnly [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Keeps [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1RoleWrites.kinds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1RoleWrites.keeps [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1RoleWrites.ledger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1RoleWrites.allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1RoleWrites.wiring [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Role_stores [propext, Classical.choice, Quot.sound]
