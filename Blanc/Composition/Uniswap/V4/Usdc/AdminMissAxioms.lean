import Blanc.Composition.Uniswap.V4.Usdc.AdminMiss
import AxiomAudit

/-! # Axiom checks for the implementations' admin-selector misses -/

#expect_axioms Blanc.V4.Usdc.V2Miss.walk [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V21Miss.walk [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V22Miss.walk [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.v1_admin_miss
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.v2_admin_miss
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.v21_admin_miss
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.v22_admin_miss
  [propext, Classical.choice, Quot.sound]
