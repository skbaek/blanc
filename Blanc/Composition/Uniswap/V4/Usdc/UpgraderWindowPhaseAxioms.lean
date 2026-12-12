import Blanc.Composition.Uniswap.V4.Usdc.UpgraderWindowPhase
import AxiomAudit

/-! # Axiom check for the upgrader phase and carry within a seeded window -/

#expect_axioms Blanc.V4.Usdc.UpgraderWindowPhase.window_phase_and_stretch
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderWindowPhase.window_phase_and_stretch_local
  [propext, Classical.choice, Quot.sound]
