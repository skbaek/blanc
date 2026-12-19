import Blanc.Composition.Uniswap.V4.Usdc.V2GrantBody
import AxiomAudit

/-! Exact dependencies of the three V2 signed allowance encoders. -/

#expect_axioms Blanc.Lift.step_contextRead [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Permit.signerMatches [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Grant.window [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Grant.signedResult [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Grant.signed66 [propext, Classical.choice]
#expect_axioms Blanc.V4.Usdc.Authorization.Grant.signed70 [propext, Classical.choice]
#expect_axioms Blanc.V4.Usdc.Authorization.Grant.signed72 [propext, Classical.choice]
