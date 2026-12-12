import Blanc.Uniswap.V4.Usdc.UpgraderDeath
import AxiomAudit

/-! # Axiom check for the admin word when an upgrader is deleted -/

#expect_axioms Blanc.V4.Usdc.UpgraderDeath.death_home [propext, Classical.choice, Quot.sound]
