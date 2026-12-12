import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallFrame
import AxiomAudit

/-! # Exact axiom checks of the frame a withdrawal call runs -/

#expect_axioms Blanc.V4.Proof.Lp.transactionPrepare_warm [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.Lp.topPrepare_keeps [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.managerForks_access [propext]
#expect_axioms Blanc.V4.Proof.posm_not_precompile [propext]
#expect_axioms Blanc.V4.Proof.Lp.rootSelfWarm [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.CodeHeldFrame.posm_route [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.Lp.enter_not_done_posm [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.CallFrameFacts.child [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.tried_eq_of_runs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.triedCall_frame [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.withdrawalCall_frame [propext, Classical.choice, Quot.sound]
