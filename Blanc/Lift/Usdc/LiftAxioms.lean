import Blanc.Lift.Usdc.Proxy.Lift
import Blanc.Lift.Usdc.Proxy.Control
import Blanc.Lift.Usdc.Impl.Lift
import Blanc.Lift.Usdc.Lib.Lift
import AxiomAudit

/-! # Exact axiom audit for the three USDC lifts at block 21688329 and the proxy control -/

#expect_axioms Blanc.Lift.Usdc.Proxy.lift
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.Impl.lift
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.Lib.lift
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.Proxy.cert_call_mutant_rejected
  [propext, Classical.choice, Quot.sound]
