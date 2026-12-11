import Blanc.Uniswap.V4.Proof.WithdrawalJoinPayments
import AxiomAudit

/-! # Axiom audit for what the actual removal site owes the two takes, from the execution -/

#expect_axioms Blanc.V4.Headline.mem_everywhere_nested [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.step_mem_everywhere_keeping [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.mem_everywhere_keeping_of_ownCalls [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.node_of_prefix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.spawn_facts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.spawn_scope [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.ActualCallback.scope [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.spawn_tracked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.take_reached [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.etherTokenReachedSites_of_scope [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.landingSeeds_hashed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.removalPaymentSite_of_scope [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.executionEntryFacts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.removalCurrencyWords [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.removalRecipient [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.tget_accountDeltaWorld_other [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.receipt_world_unique [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.NegativeModifyCore.tail_exists [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.NegativeModifyCore.unlockKept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.tget_callbackWorld_unlockKey [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.negativeSiteFacts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.tget_twoPosts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.receipt_code [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.zeroSiteFacts [propext, Classical.choice, Quot.sound]
