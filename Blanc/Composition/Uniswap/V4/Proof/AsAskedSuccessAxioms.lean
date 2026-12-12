import Blanc.Composition.Uniswap.V4.Proof.AsAskedSuccess
import AxiomAudit

/-! # Exact axiom checks of the success chain of an addition or removal request -/

#expect_axioms Blanc.V4.Proof.enter_not_done_of_big [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modifyFrame_word [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modifyFrame_spawn_route [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ScopeFrame.managerFrame [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callbackHop [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.unlockHop [propext, Classical.choice, Quot.sound]
