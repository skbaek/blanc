import Blanc.Composition.Uniswap.V4.Usdc.UpgraderJointAssembly
import AxiomAudit

/-! # Axiom check for the implementation track and all three upgrader phases -/

#expect_axioms Blanc.V4.Usdc.UpgraderJointAssembly.usdcImplTrack_and_windowPhases
  [propext, Classical.choice, Quot.sound]
