import Blanc.Uniswap.V4.Usdc.UpgraderFreePtr
import AxiomAudit

/-! # Free-pointer observations for each deployed upgrader -/

#expect_axioms Blanc.V4.Usdc.UpgraderFreePtr.v2 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.UpgraderFreePtr.v21 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.UpgraderFreePtr.v22 [propext, Classical.choice, Quot.sound]
