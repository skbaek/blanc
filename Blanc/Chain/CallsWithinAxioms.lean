import Blanc.Chain.CallsWithin
import AxiomAudit

/-! # Exact axiom checks of one list's calls among another's (contract-neutral) -/

#expect_axioms Blanc.Chain.CallView.CallsWithin.refl [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.CallsWithin.trans [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.CallsWithin.append [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.callsWithin_append_left [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.callsWithin_append_right [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.CallsWithin.append_both [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.callsWithin_keeping [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.callsWithin_call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.callsWithin_of_mem_everywhere [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.CallsWithin.forall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.callsWithin_kept [propext, Classical.choice, Quot.sound]
