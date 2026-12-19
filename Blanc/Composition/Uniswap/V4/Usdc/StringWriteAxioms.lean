import Blanc.Composition.Uniswap.V4.Usdc.V2StringTags
import Blanc.Composition.Uniswap.V4.Usdc.StringWrite
import AxiomAudit

/-! Dependencies of the shared string assignment proof and its USDC instances. -/

#expect_axioms Blanc.Lift.StoresToReturn.callStack [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.StoresToReturn.storeStack [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcStringStore.continue_lt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcStringStore.inc_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcStringStore.exitStores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcStringStore.copyStores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcStringStore.stores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcStringStore.shortValue_low [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcStringStore.longValue_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcStringStore.oldCount_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.stringTail_room [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.clearIndex [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.stringWrite_kind [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.stringStores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v2StringWriter [propext, Classical.choice]
#expect_axioms Blanc.V4.Usdc.v21StringWriter [propext, Classical.choice]
#expect_axioms Blanc.V4.Usdc.v22StringWriter [propext, Classical.choice]
