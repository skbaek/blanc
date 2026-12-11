import Blanc.Uniswap.V4.Usdc.WindowAssembly
import AxiomAudit

/-! # Axiom checks for USDC's window-indexed assembly -/

#expect_axioms Blanc.V4.Usdc.WindowAssembly.usdcImplTrack_of_inputs
  [propext, Classical.choice, Quot.sound]
