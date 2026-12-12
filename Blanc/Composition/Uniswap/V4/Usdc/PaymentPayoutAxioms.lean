import Blanc.Composition.Uniswap.V4.Usdc.PaymentPayout
import AxiomAudit

/-! # Axiom audit for USDC PaymentPayout -/

#expect_axioms Blanc.V4.Usdc.Payment.payout [propext, Classical.choice, Quot.sound]
