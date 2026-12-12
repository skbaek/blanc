import Blanc.Composition.Uniswap.V4.Proof.IsolationPositionWords
import AxiomAudit

/-! # Exact axiom checks of the manager's position words after a request's liquidity call -/

#expect_axioms Blanc.Chain.CallView.RanAt.resumed_drop [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.wordsCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.tail_posWords [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callback_tailHyps [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callback_posWords_after [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.RanAt.not_beyond_of_quietPrefix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.manager_next_posWords [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.unlock_tailHyps [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modify_tailHyps [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.request_posWords_after [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.withoutUnlock_child_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.withoutUnlock_posWords_after [propext, Classical.choice, Quot.sound]
