import Blanc.Uniswap.V4.Usdc.UpgraderConduct
import AxiomAudit

/-! # Axiom checks for the USDC upgraders' conduct -/

#expect_axioms Blanc.V4.Usdc.UpgraderConduct.upgraderV2_2_keeps
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderConduct.spine_bound
  [propext, Classical.choice, Quot.sound]
