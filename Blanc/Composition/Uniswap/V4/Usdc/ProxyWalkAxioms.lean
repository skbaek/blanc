import Blanc.Composition.Uniswap.V4.Usdc.ProxyWalk
import AxiomAudit

/-! # Axiom checks for the deployed USDC proxy's own steps -/

#expect_axioms Blanc.V4.Usdc.ProxyWalk.proxy_frame
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.ProxyWalk.proxy_operandSafe
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.ProxyWalk.proxy_store_or_delegate
  [propext, Classical.choice, Quot.sound]
