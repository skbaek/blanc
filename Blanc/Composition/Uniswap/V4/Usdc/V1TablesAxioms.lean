import Blanc.Composition.Uniswap.V4.Usdc.V1AdminDispatch
import AxiomAudit

/-! Exact checks for administrative mapping and master-minter writes. -/

#expect_axioms Blanc.V4.Usdc.v1OutsideBook [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.storage_of_local_next [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.StoresToReturn.suffixInv [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.StoresToReturn.callNextEdge [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Initialized_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.WordBits.U256.packedAddress_high [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.cpsPre_dupInput [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.StoresToReturn.callNextAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.StoresToReturn.suffixAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1AdminWrites.ledger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1AdminWrites.allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1Walk.hashPairSeen [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1MasterMinter_stores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1Tables.stores [propext, Classical.choice, Quot.sound]
