import Blanc.Composition.Uniswap.V4.Usdc.AdminHistory
import AxiomAudit

/-! # Axiom checks for the three recorded USDC admin openings -/

#expect_axioms Blanc.V4.Usdc.AdminHistory.opening_in_range
  [propext]

#expect_axioms Blanc.V4.Usdc.AdminHistory.opening_roots
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.AdminHistory.adminRoots_of_reads
  [propext, Classical.choice, Quot.sound]
