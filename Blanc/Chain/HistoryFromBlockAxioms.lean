import Blanc.Chain.HistoryFromBlock
import AxiomAudit

/-! Exact dependencies for the Chain/HistoryFromBlock proofs. -/

#expect_axioms Blanc.Chain.linked_from_block [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.fromBlock_first [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.fromBlock_time [propext, Classical.choice, Quot.sound]
