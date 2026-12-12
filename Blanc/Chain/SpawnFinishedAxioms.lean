import Blanc.Chain.SpawnFinished
import AxiomAudit

/-! # Exact axiom checks of a successful spawn on a finished frame's spine (contract-neutral) -/

#expect_axioms Blanc.Chain.CallView.spine_exit_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.spawn_ranAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.call_ranAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.RanAt.next_onSpine [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.visit_mem_spine_of_noSpawn [propext, Classical.choice, Quot.sound]
