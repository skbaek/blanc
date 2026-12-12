import Blanc.Composition.Uniswap.V4.Proof.IsolationUnlockedWalk
import AxiomAudit

/-! # Exact axiom checks of the unlocked walk -/

#expect_axioms Blanc.V4.Proof.unlockCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.UnlockFrm.nodes [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.UnlockFrm.child [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.managerConstApart_of_block [propext, Classical.choice, Quot.sound]
