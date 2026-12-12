import Blanc.Composition.Uniswap.V4.Proof.IntegrityPosmStep
import AxiomAudit

/-! # Exact axiom audit for the Posm per-step rule of the integrity carry (C2, U3) -/

#expect_axioms Blanc.V4.Proof.Upto.index
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.bits_idBits_eq
  [propext]
#expect_axioms Blanc.V4.Proof.IntegrityInv.of_agree
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInvIn.of_agree
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posm_code_noSelfdestruct
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmFrame.not_selfdestruct
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.spine_coded
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.lockKept_of_callsRestore
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInv.seen
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInvIn.seen
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.notPermits_of_not_accepted
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmFrame.recipient
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmFrame.next_word
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmFrame.next_manager
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInv.not_lockerPasses
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInvIn.not_lockerPasses
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmStepHyps.stores
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmStepHyps.not_senderPasses
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmStepHyps.not_lockerPasses
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SpineUpTo.at_upto
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SpineUpTo.not_checkedBefore
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SpineUpTo.not_checkedEarlier
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmStepHyps.recipient
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmStepHyps.next_word
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmStepHyps.next_manager
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmStepHyps.instruction
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmStepHyps.next
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmStepHyps.halt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmStepHyps.callDone
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmStepHyps.enter
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.integrityInv_rollback
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.integrityInvIn_rollback
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.integritySeen_ran
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.integritySeenIn_ran
  [propext, Classical.choice, Quot.sound]
