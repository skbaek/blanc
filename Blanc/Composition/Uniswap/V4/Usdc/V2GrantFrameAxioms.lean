import Blanc.Composition.Uniswap.V4.Usdc.V2GrantFrame
import AxiomAudit

/-! Exact dependencies of the V2 signed entry points and allowance cases. -/

#expect_axioms Blanc.V4.Usdc.Authorization.Grant.noFinish [propext, Classical.choice]
#expect_axioms Blanc.V4.Usdc.Authorization.Grant.signerV2 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.mainnetAllowanceCases [propext, Classical.choice, Quot.sound]
