import Blanc.Chain.HistoryBlockContext
import AxiomAudit

/-! Block context and timestamp order. -/

#expect_axioms Blanc.Chain.body_recorded_block [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.execution_block [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.timestamp_le_of_index [propext, Classical.choice, Quot.sound]
