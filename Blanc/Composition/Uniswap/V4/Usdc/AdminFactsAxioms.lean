import Blanc.Composition.Uniswap.V4.Usdc.AdminFacts
import AxiomAudit

/-! # Axiom checks for the USDC admin window inputs -/

#expect_axioms Blanc.V4.Usdc.AdminFacts.adminSends_of_codeless
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.AdminFacts.adminSendsOnce_of_codeless
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.AdminFacts.adminFrameAtRoot_of_codeless
  [propext, Classical.choice, Quot.sound]
