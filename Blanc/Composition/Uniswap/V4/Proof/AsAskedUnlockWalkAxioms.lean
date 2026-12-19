import Blanc.Composition.Uniswap.V4.Proof.AsAskedUnlockWalk
import AxiomAudit

/-! # Exact axiom checks of the walk giving a finished `modifyLiquidities` frame's successful `unlock` -/

#expect_axioms Blanc.V4.Proof.ends_call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.unlockClosed_checked [propext, Classical.choice]
#expect_axioms Blanc.V4.Proof.modifyArmEnds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.fromStartEnds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modifyLiquidities_unlock_ok [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modifyArmFirst [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modifyLiquidities_firstCall [propext, Classical.choice, Quot.sound]
