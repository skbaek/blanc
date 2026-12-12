import Blanc.Composition.Uniswap.V4.Usdc.V22SignedPayGuards
import AxiomAudit

#expect_axioms Blanc.V4.Usdc.Authorization.SignedPay22.guarded [propext, Classical.choice, Quot.sound]
