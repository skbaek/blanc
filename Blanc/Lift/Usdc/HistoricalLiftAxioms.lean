import Blanc.Lift.Usdc.ImplV1.Lift
import Blanc.Lift.Usdc.ImplV2.Lift
import Blanc.Lift.Usdc.ImplV2_1.Lift
import Blanc.Lift.Usdc.UpgraderV2.Lift
import Blanc.Lift.Usdc.UpgraderV2_1.Lift
import Blanc.Lift.Usdc.UpgraderV2_2.Lift
import AxiomAudit

/-! # Axioms of the six historical USDC runtime lifts -/

#expect_axioms Blanc.Lift.Usdc.ImplV1.lift
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.ImplV2.lift
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.ImplV2_1.lift
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.UpgraderV2.lift
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.UpgraderV2_1.lift
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.UpgraderV2_2.lift
  [propext, Classical.choice, Quot.sound]
