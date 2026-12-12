import Blanc.Composition.Uniswap.V4.Usdc.ProxyCarry
import AxiomAudit

/-! # Axiom checks for the proxy-slot carry of a whole proxy frame -/

#expect_axioms Blanc.V4.Usdc.ProxyCarry.spine_flat_carry
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.ProxyCarry.proxy_slots_of_children
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.ProxyCarry.proxy_slots_nonadmin
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.ProxyCarry.proxy_frame_slots
  [propext, Classical.choice, Quot.sound]
