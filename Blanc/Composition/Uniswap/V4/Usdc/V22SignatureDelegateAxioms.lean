import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureDelegate
import AxiomAudit

/-! Exact dependencies of direct delegation and its nested authorization record. -/

#expect_axioms Blanc.Chain.CallView.RanAt.recorded [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.delegateRun [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.delegateReply [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Signature.Accepted.enclosing [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Signature.delegated [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Lift.delegateInputs [propext, Classical.choice, Quot.sound]
