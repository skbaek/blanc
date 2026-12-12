import Blanc.Composition.Uniswap.V4.Usdc.V22SignedPayBody
import AxiomAudit

#expect_axioms Blanc.V4.Usdc.Authorization.SignedPay22.transfer [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.SignedPay22.receivePay [propext, Classical.choice, Quot.sound]
