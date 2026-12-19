import Blanc.Composition.Uniswap.V4.Usdc.PaymentAnswer
import AxiomAudit

/-! # Axiom audit for USDC PaymentAnswer -/

#expect_axioms Blanc.V4.Usdc.Payment.usdc_ordinary [propext]
#expect_axioms Blanc.V4.Usdc.Payment.accepted [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Payment.answers [propext, Classical.choice, Quot.sound]
