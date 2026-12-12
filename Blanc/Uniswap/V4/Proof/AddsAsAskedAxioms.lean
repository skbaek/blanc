import Blanc.Uniswap.V4.Proof.AddsAsAsked
import AxiomAudit

/-! # Exact axiom checks of the additions assembly (WP6) -/

#expect_axioms Blanc.V4.Proof.addCalldata_words [propext, Quot.sound]
#expect_axioms Blanc.V4.Proof.positionNamed_addCalldata [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.liquidityAsked_addCalldata [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.action_word_of [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.increase_max0 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.increase_max1 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mint_max0 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mint_max1 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.addition_paramsLong [propext, Quot.sound]
#expect_axioms Blanc.V4.Proof.wrapI_128_eq_zero [propext, Quot.sound]
#expect_axioms Blanc.V4.Proof.replyWord_one_of_noFees [propext, Quot.sound]
#expect_axioms Blanc.V4.Proof.principal_bound_mint_noFees_of_take [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.feesOwed_of_empty [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.actionEntry_of [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.AdditionCertain.sentBy_ne_zero [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.v4_adds_as_asked_of [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.v4_removes_as_asked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintRequestIsolated [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.bits_idPrefix_of_div [propext]
#expect_axioms Blanc.V4.Proof.v4_adds_as_asked_of_named [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintAfterCallQuiet [propext, Classical.choice, Quot.sound]
