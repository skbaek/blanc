import Blanc.Composition.Uniswap.V4.Usdc.V2PermitBody
import AxiomAudit

/-! Exact dependencies of permit recovery and signer matching. -/

#expect_axioms Blanc.V4.Usdc.Authorization.Permit.bodyV2 [propext, Classical.choice]
#expect_axioms Blanc.V4.Usdc.Authorization.Permit.bodyV21 [propext, Classical.choice]
#expect_axioms Blanc.V4.Usdc.Authorization.Permit.result [propext, Classical.choice, Quot.sound]
