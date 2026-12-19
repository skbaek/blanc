import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanBlocks
import AxiomAudit

/-! # Exact axiom audit for the companion's span up to the request (C2, U6 part 1) -/

#expect_axioms Blanc.V4.Proof.removalCallWith_eq_actionsRequest
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.removalActions_spare
  [propext]
#expect_axioms Blanc.V4.Proof.NobodyNewIn.of_nil
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.CallersSlotsApartIn.nil
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.leftTheSame_of_nobodyNew
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.exists_getElem_of_mem_drop
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.span_reading
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.spanBlocks
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.carryRecordedMembers
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.mem_everywhere_map_executionDid
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.message_booksOn
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.operation_books
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.recorded_books
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ScopeFrame.ofListedRoot
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.root_call_listed
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.filedRootStep
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.integrityRootStep
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.managerApart_of_hashed
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.hashStepsSeen_of_listed
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.landing_rootsOK
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.codesAt_now
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.transactionStart_books
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.spanLanding
  [propext, Classical.choice, Quot.sound]
