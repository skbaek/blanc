import Blanc.Composition.Uniswap.V4.Usdc.ProxySuccess
import AxiomAudit

/-! # Axiom checks for the proxy's success propagation -/

#expect_axioms Blanc.V4.Usdc.ProxySuccess.proxy_nonadmin_finish
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.ProxySuccess.proxy_nonadmin_finish_of_selector
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.ProxySuccess.delegate_run
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Lift.delegatecallNode_success
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.ProxySuccess.proxy_caller_admin
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.ProxySuccess.proxy_caller_admin_at
  [propext, Classical.choice, Quot.sound]
