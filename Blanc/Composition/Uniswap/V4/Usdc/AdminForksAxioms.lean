import Blanc.Composition.Uniswap.V4.Usdc.AdminForks
import AxiomAudit

/-! # Axiom checks for the USDC scope from the mainnet fork schedule -/

#expect_axioms Blanc.V4.Usdc.AdminForks.mainnet_underUsdcForks
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.AdminForks.usdcForkScope_admin_rules
  [propext]
