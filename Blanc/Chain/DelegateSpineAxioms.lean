import Blanc.Chain.DelegateSpine
import AxiomAudit

/-! # Exact axiom audit for the guard of a delegation-closed set from spine and operand facts -/

#expect_axioms Blanc.Chain.eventsFrom_visit_on_spine
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.root_visit_on_spine
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.memberGuarded_of_frames
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.MemberSpineSafe.of_codes
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.delegateSafe_of_noDelegateOrDestruct
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.memberGuarded_of_spine
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.root_pc_zero
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.history_member_codes_of_spine
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.delegateSafe_of_operand
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.memberGuarded_of_operands
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.history_member_codes_of_operands
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.history_member_codes_of_operandSafe
  [propext, Classical.choice, Quot.sound]
