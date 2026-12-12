import Blanc.Composition.Uniswap.V4.Usdc.ManagerSignature
import AxiomAudit

/-! # Axiom audit for USDC ManagerSignature -/

#expect_axioms Blanc.V4.Usdc.Books.manager_entry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.manager_cannot_sign [propext, Classical.choice, Quot.sound]
