import Blanc.Composition.Uniswap.V4.Usdc.V22SignedPayRoute
import AxiomAudit

#expect_axioms Blanc.V4.Usdc.Authorization.SignedPay22.fixed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.SignedPay22.dynamic [propext, Classical.choice, Quot.sound]
