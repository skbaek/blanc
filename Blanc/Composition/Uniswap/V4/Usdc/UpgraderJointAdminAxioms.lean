import Blanc.Composition.Uniswap.V4.Usdc.UpgraderJointAdmin
import AxiomAudit

/-! # Axiom checks for the USDC track and global admin facts derived from readings -/

#expect_axioms Blanc.V4.Usdc.UpgraderJointAdmin.usdcImplTrack_and_admin_of_roots
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderJointAdmin.usdcImplTrack_and_admin_of_reads
  [propext, Classical.choice, Quot.sound]
