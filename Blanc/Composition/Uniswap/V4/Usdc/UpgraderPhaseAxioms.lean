import Blanc.Composition.Uniswap.V4.Usdc.UpgraderPhase
import AxiomAudit

/-! # Axiom checks for the upgrader's phase discharge -/

#expect_axioms Blanc.V4.Usdc.UpgraderPhase.held_of_phase
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderPhase.coded_of_phase
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderPhase.usdcImplTrack_of_phase
  [propext, Classical.choice, Quot.sound]
