import Blanc.Composition.Uniswap.V4.Usdc.V2Recovery
import AxiomAudit

/-! ECRECOVER dispatch, output and recorded USDC signer word. -/

#expect_axioms Blanc.Chain.ecrecover_output [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.enter_ecrecover_output [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.spine_call_record [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.staticcall_direct [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.staticcall_precompile [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.recoveryBytes [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.recoveryWord [propext, Classical.choice, Quot.sound]
