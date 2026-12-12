import Blanc.Lift.SpineStoreCount
import AxiomAudit

/-! Axiom checks for next-instruction count bounds on a certified spine. -/

#expect_axioms Blanc.Lift.SFunc.RunSpine.count_next_le [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SFunc.RunSpine.count_next_le_of_stop [propext, Classical.choice, Quot.sound]
