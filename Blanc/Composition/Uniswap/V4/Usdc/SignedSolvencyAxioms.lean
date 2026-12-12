import Blanc.Composition.Uniswap.V4.Usdc.SignedSolvency
import AxiomAudit

/-! # Solvency for USDC on the manager history -/

#expect_axioms Blanc.V4.Usdc.Books.CreationObservations.solvent
  [propext, Classical.choice, Quot.sound]
