import Blanc.Composition.Uniswap.V4.Proof.RemovesAsAsked
import AxiomAudit

/-! # Exact axiom checks of the removals assembly (WP7) -/

#expect_axioms Blanc.V4.Proof.calldataWord_succ_of [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.calldataWord_zero_of [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ofInt_bits_intWord [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.removeCalldata_words [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.sel_drop_length [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.positionNamed_removeCalldata [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.liquidityAsked_negated [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.liquidityAsked_removeCalldata [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.decreaseParams_drop [propext]
#expect_axioms Blanc.V4.Proof.decrease_word [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.decrease_min0 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.decrease_min1 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.removal_paramsLong [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.result_of_reply [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.liq_listed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.request_untouched [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.v4_removes_as_asked_of [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.removalRequestIsolated [propext, Classical.choice, Quot.sound]
