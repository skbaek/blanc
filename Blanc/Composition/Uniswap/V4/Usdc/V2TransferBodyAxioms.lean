import Blanc.Composition.Uniswap.V4.Usdc.V2TransferBody
import AxiomAudit

/-! Exact dependencies of the raw balance transfer effects. -/

#expect_axioms Blanc.Lift.readMappingKeyLast [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.LocatedReturn.call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.LocatedReturn.storeAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.LocatedReturn.store [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.LocatedReturn.logThree [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.LocatedReturn.hashPair [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawTransfer.run [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawTransfer.v21Effect [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawTransfer.v2Effect [propext, Classical.choice, Quot.sound]
