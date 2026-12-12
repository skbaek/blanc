import Blanc.Composition.Uniswap.V4.Proof.IsolationLockedWalk
import AxiomAudit

/-! # Exact axiom checks of the locked walk -/

#expect_axioms Blanc.V4.Proof.locked_of_accountKept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.RanAt.locked_resumes [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.locked_messageEdge [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.lockedWalk [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.entered_unlocked_of_modifyCall [propext, Classical.choice, Quot.sound]
