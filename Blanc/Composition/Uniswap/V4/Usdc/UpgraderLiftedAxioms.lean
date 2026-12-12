import Blanc.Composition.Uniswap.V4.Usdc.UpgraderLifted
import AxiomAudit

/-! # Axiom audit for USDC UpgraderLifted -/

#expect_axioms Blanc.V4.Usdc.UpgraderConduct.observed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.UpgraderConduct.lifted [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.UpgraderConduct.readings [propext, Classical.choice, Quot.sound]
