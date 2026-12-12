import Blanc.Composition.Uniswap.V4.Proof.MintCarryLiq
import AxiomAudit

/-! # Exact axiom checks of route Y's `modifyLiquidity` crossing -/

#expect_axioms Blanc.V4.Proof.readsWords_of_respect [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.scope_enter [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.scope_returned [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.scope_callDone [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.scope_haltOther [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.scope_haltPosm [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.scope_halt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.scope_next_posmOther [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintFrm.strangerCallback_books [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintNamed.of_posm [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintNamed_respect [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintNamed.mintInv [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mgr_descend [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.liqM_descend [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.extendCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.namedCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.liqM_posWords [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.liqCross_of [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.actionMint_of [propext, Classical.choice, Quot.sound]
