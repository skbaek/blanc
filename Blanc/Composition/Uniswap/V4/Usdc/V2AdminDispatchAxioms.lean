import Blanc.Composition.Uniswap.V4.Usdc.V2AdminDispatch
import AxiomAudit

/-! Exact dependencies of slot 8 preservation and the V2 administrative cases. -/

#expect_axioms Blanc.Lift.WordBits.U256.maskedAddress_high [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.StoresToReturn.storeQuietTail [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.BinaryDispatch.LocalOps.of_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.minterStore_classified [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.initStep [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.initFlag_zeroTest [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v2Minter [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v21Minter [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22Minter [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v2Initialized [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v21Initialized [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22Initialized_of_flag [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22Initialized [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.OutsideBook.kinds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v2OutsideBook [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v21OutsideBook [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22OutsideBook_of_flag [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22OutsideBook [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22MinterStores [propext, Classical.choice, Quot.sound]
