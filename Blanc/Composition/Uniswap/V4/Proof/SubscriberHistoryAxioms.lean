import Blanc.Composition.Uniswap.V4.Proof.SubscriberHistoryCall
import AxiomAudit

/-! # Axiom check for the subscriber history invariant (Upgrade A) -/

#expect_axioms Blanc.V4.Proof.unlockedUnsubCarry
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.subOk_frame
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.subOk_history
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.subscriber_set_at_block_end
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.subOk_landing
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.subscriber_set_at_call
  [propext, Classical.choice, Quot.sound]
