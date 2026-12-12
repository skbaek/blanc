import Blanc.Lift.AlmProxy.Lift
import Blanc.Lift.AlmProxy.Control
import AxiomAudit

/-! # Exact axiom audit for the `ALMProxy` lift and its control -/

#expect_axioms Blanc.Lift.AlmProxy.lift
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.AlmProxy.cert_call_mutant_rejected
  [propext, Classical.choice, Quot.sound]
