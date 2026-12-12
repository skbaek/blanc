import Blanc.Uniswap.V4.Usdc.V2Arithmetic
import AxiomAudit

/-! Exact dependencies of the checked arithmetic return proofs. -/

#expect_axioms Blanc.Lift.SFunc.RunSpine.noRet_some_false [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcCheckedMath.sub_exact [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcCheckedMath.add_exact [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcCheckedMath.credit_run [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcCheckedMath.debit_run [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcCheckedMath.debitMessage_run [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcCheckedMath.debitViaMessage_run [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v2Arithmetic [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v21Arithmetic [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22Arithmetic [propext, Classical.choice, Quot.sound]
