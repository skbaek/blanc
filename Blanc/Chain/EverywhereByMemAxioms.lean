import Blanc.Chain.EverywhereByMem
import AxiomAudit

/-! # Exact axiom checks of membership in the effect-order walk -/

#expect_axioms Blanc.Chain.CallView.mem_everywhere_append [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.mem_everywhere_splitAfterFirstCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.mem_everywhereBy [propext, Classical.choice, Quot.sound]
