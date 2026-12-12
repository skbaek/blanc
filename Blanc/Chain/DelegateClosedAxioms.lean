import Blanc.Chain.DelegateClosed
import AxiomAudit

/-! # Exact axiom audit for code persistence of a delegation-closed set of accounts -/

#expect_axioms Blanc.Chain.spawn_runs_member_code
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.frame_visit_member_code_routed
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.frame_visit_member_code
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.root_noSelfdestruct
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.stepRun_member_codes
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.body_member_codes
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.blockRun_member_codes
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.isHistory_member_codes
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.history_member_codes
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.history_member_codes_rooted
  [propext, Classical.choice, Quot.sound]
