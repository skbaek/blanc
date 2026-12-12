import Blanc.Composition.Uniswap.V4.Usdc.V22SignedPayPack
import AxiomAudit

#expect_axioms Blanc.V4.Usdc.Authorization.SignedPay22.verified [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.SignedPay22.packed [propext, Classical.choice, Quot.sound]
