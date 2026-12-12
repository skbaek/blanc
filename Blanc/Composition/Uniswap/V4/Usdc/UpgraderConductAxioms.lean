import Blanc.Composition.Uniswap.V4.Usdc.UpgraderConduct
import Blanc.Composition.Uniswap.V4.Usdc.UpgraderKeepsV2
import Blanc.Composition.Uniswap.V4.Usdc.UpgraderKeepsV2_1
import AxiomAudit

/-! # Axiom checks for the USDC upgraders' conduct -/

#expect_axioms Blanc.V4.Usdc.UpgraderConduct.upgraderV2_2_keeps
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderConduct.spine_bound
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderConduct.V2.upgraderV2_keeps
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderConduct.V2_1.upgraderV2_1_keeps
  [propext, Classical.choice, Quot.sound]
