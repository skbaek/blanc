import Blanc.Chain.StorageCarry
import AxiomAudit

/-! # Exact axiom audit for a member's storage carried through a history -/

#expect_axioms Blanc.Chain.StoreCarry.of_kept
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.StoreCarry.refl
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.StoreCarry.trans
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.frame_carry
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.root_carry
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.top_carry
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.op_carry
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.body_carry
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.block_carry
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.history_storage_carry
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.history_storage_carry_after
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.ownFramesCarry_of_members
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.history_storage_carry_of_members
  [propext, Classical.choice, Quot.sound]
