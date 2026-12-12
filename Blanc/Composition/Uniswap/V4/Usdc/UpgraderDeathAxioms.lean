import Blanc.Composition.Uniswap.V4.Usdc.UpgraderDeath
import AxiomAudit

/-! # Axiom check for the admin word when an upgrader is deleted -/

#expect_axioms Blanc.V4.Usdc.UpgraderDeath.death_home [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.UpgraderDeath.home_at_root [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.UpgraderDeath.alive_not_deleting_at_home [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.UpgraderDeath.opening_root_not_deleting [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.UpgraderDeath.upgrader_settled_slots [propext, Classical.choice, Quot.sound]
