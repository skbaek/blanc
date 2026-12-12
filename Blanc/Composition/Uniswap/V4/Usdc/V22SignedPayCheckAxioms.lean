import Blanc.Composition.Uniswap.V4.Usdc.V22SignedPayCheck
import AxiomAudit

#expect_axioms Blanc.V4.Usdc.Authorization.SignedPay22.checkSignature [propext, Classical.choice, Quot.sound]
