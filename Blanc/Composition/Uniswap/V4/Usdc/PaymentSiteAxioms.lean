import Blanc.Composition.Uniswap.V4.Usdc.PaymentSite
import AxiomAudit

/-! # Axiom audit for USDC PaymentSite -/

#expect_axioms Blanc.V4.Usdc.Payment.Site.child [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Payment.Site.payment [propext, Classical.choice, Quot.sound]
