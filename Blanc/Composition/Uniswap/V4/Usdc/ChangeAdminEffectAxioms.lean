import Blanc.Composition.Uniswap.V4.Usdc.ChangeAdminEffect
import AxiomAudit

/-! # Axiom checks for the effect of the admin's `changeAdmin` -/

#expect_axioms Blanc.V4.Usdc.ChangeAdminEffect.changeAdmin_stores
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.ChangeAdminEffect.changeAdmin_effect
  [propext, Classical.choice, Quot.sound]
