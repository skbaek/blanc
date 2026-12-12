import Blanc.Composition.Uniswap.V4.Usdc.UpgraderConductV2Call
import Blanc.Composition.Uniswap.V4.Usdc.UpgraderConductV2_1Call
import Blanc.Composition.Uniswap.V4.Usdc.UpgraderConductV2_2Call
import AxiomAudit

/-! # Trust checks for the upgrader call reports -/

#expect_axioms Blanc.Lift.CallDataTrack.sound
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderConduct.callConduct_of_check
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderConduct.upgraderV2_1_callConduct
  [propext, Classical.choice, Quot.sound]


#expect_axioms Blanc.V4.Usdc.UpgraderConduct.upgraderV2_callConduct
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderConduct.upgraderV2_2_callConduct
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderConduct.handback_of_check
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderConduct.upgraderV2_handback
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderConduct.upgraderV2_1_handback
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderConduct.upgraderV2_2_handback
  [propext, Classical.choice, Quot.sound]
