import Blanc.Composition.Uniswap.V4.Usdc.V2Digest
import AxiomAudit

/-! Recovered signers across the EIP-712 digest helpers. -/

#expect_axioms Blanc.Lift.LocatedReturn.callMemory [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Recover.digestV2 [propext, Classical.choice]
#expect_axioms Blanc.V4.Usdc.Authorization.Recover.digestV21 [propext, Classical.choice]
#expect_axioms Blanc.V4.Usdc.Authorization.Recover.digestResult [propext, Classical.choice, Quot.sound]
