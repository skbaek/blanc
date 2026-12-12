import Blanc.Composition.Uniswap.V4.Usdc.V22SignedPayFields
import AxiomAudit

#expect_axioms Blanc.V4.Usdc.Authorization.SignedPay22.fieldsChecked [propext, Classical.choice, Quot.sound]
