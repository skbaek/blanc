import Blanc.Composition.Uniswap.V4.Usdc.PaymentInput
import AxiomAudit

/-! # Axiom audit for USDC PaymentInput -/

#expect_axioms Blanc.V4.Usdc.Payment.packet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Payment.key_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Payment.word_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Payment.unpaused [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Payment.implementation [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Payment.implementation_address [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Payment.ordinary [propext]
#expect_axioms Blanc.V4.Usdc.Payment.direct [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Payment.proxy [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Payment.funded [propext, Classical.choice, Quot.sound]
