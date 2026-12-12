import Blanc.Composition.Uniswap.V4.Usdc.AdminSilence
import AxiomAudit

/-! Exact axiom check for frame caller exclusion from the USDC admin's nonce observation. -/

#expect_axioms Blanc.V4.Usdc.usdc_admin_history
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.usdc_admin_silent_callers
  [propext, Classical.choice, Quot.sound]
