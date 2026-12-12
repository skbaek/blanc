import Blanc.Composition.Uniswap.V4.Usdc.MainnetStores
import AxiomAudit

/-! Exact dependencies of the initializer walk and the four-version frame guards. -/

#expect_axioms Blanc.Lift.BinaryDispatch.acceptedIn [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.BinaryDispatch.suffixKeys [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.BinaryDispatch.callSuffix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcStringDecode.oneStores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcStringDecode.twoStores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Upgrade.Checked.assignStores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Upgrade.nameV2 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Upgrade.nameV21 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Upgrade.nameV22 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Upgrade.symbolV22 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Upgrade.v2NameBody [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Upgrade.v21NameBody [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Upgrade.v22NameBody [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Upgrade.v22SymbolBody [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22SymbolStores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v2_classified [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v21_classified [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22_classified [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v2ProxyFields [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.mainnetClassified [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.mainnetSlotsUntouched [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.mainnetStoresKeepWellFormed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.mainnetDelegatesOnly [propext, Classical.choice, Quot.sound]
