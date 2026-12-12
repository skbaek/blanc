import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanPrefix
import AxiomAudit

/-! # Exact axiom audit for the span prefix of the integrity carry (C2, U5) -/

#expect_axioms Blanc.Chain.Reached.mono
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.ReachedOutside.toReached
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Reached.toOutside
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Reached.before_eq
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.tried_parentNext
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.tried_entered
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Reached.steps_tried
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.spine_zero_node
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.spine_succ_of_parentNext
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.SpineUpTo.succ
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.SpineUpTo.zero
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.everywhere_headItems_eq
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.nodeItems_mem_did
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.«enteredNode?_spawn»
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.NoCallAfter.of_parentNext
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.NoCallAfter.not_spawns
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.NoCallAfter.not_entered
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.NoCallAfter.nodeItems_eq
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.SpineCarry.toPrefix
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PrefixCarry.gives
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PrefixCarry.frame
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PrefixCarry.reached
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PrefixCarry.reached_inv
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PrefixCarry.reached_enter
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.integrityInv_enter
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.integrityInvIn_enter
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmPrefixHyps.toStep
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmPrefixHyps.ofStep
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmPrefixHyps.stores
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmPrefixHyps.not_lockerPasses
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmPrefixHyps.recipient
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmPrefixHyps.next_word
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmPrefixHyps.next_manager
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmPrefixHyps.next
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmPrefixHyps.callDone
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmPrefixHyps.enter
  [propext, Classical.choice, Quot.sound]
