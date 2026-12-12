import Blanc.Chain.DeletionWord
import AxiomAudit

/-! # Axiom checks for the word a scheduled deletion implies, and the word along a spine's suffix -/

#expect_axioms Blanc.Chain.PlaceCarry.onVisit_word_rules
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.PlaceCarry.spine_suffix_word
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.PlaceCarry.frame_raw_deletion_word
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.PlaceCarry.root_deletion_word
  [propext, Classical.choice, Quot.sound]
