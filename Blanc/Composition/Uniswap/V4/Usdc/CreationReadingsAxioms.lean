import Blanc.Composition.Uniswap.V4.Usdc.CreationReadings
import AxiomAudit

/-! # USDC books and fork conditions on the manager history -/

#expect_axioms Blanc.V4.Usdc.Books.CreationReadings.manager_books
  [propext, Classical.choice, Quot.sound]
