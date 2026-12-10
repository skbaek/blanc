import Blanc.Chain.SpineCarry
import Blanc.Chain.TransientRestored
import AxiomAudit

/-! # Exact axiom audit for the generic spine carry and transient restoration -/

#expect_axioms Blanc.Chain.CallView.SpineCarry.frame
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.SpineCarry.root
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.seen_blockDid
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.RanAt.rollback_words
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.parentNext_rollback_words
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.DoneAt.kept
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.transient_restored_scoped
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.transient_restored
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.root_restores
  [propext, Classical.choice, Quot.sound]
