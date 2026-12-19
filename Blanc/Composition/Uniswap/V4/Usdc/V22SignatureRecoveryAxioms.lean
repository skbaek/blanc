import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureRecovery
import AxiomAudit

/-! Exact dependencies of the V2.2 library recovery path and branch dispatch. -/

#expect_axioms Blanc.V4.Usdc.Authorization.Recover.library [propext, Classical.choice]
#expect_axioms Blanc.V4.Usdc.Authorization.Signature.finish [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Signature.unpack [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Signature.recoverPath [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Signature.check [propext, Classical.choice, Quot.sound]
