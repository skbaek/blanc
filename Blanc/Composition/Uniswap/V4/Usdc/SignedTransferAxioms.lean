import Blanc.Composition.Uniswap.V4.Usdc.SignedTransfer
import AxiomAudit

/-! # Axiom audit for USDC SignedTransfer -/

#expect_axioms Blanc.V4.Usdc.Authorization.signedTransfer [propext, Classical.choice, Quot.sound]
