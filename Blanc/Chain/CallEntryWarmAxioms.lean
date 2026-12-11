import Blanc.Chain.CallEntryWarm
import AxiomAudit

/-! # Exact axiom checks of a frame's own account and sender warm where it starts (contract-neutral) -/

#expect_axioms Blanc.Chain.MessageOp.step_spawn_caller [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.MessageOp.step_spawn_recipient [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.spine_warm [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.selfWarm_child [propext, Classical.choice, Quot.sound]
