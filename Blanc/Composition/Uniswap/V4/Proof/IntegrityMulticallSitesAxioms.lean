import Blanc.Lift.UniswapV4.PositionManager.DelegateSite
import Blanc.Lift.UniswapV4.PoolManager.MulticallSelector
import AxiomAudit

/-!
# The axioms the multicall walk theorems reach (W-i, W-ii)

Each row fails this file's elaboration unless the named proof reaches exactly the axioms listed,
by the pinned Jaune's from-scratch walk (`#expect_axioms`, module `AxiomAudit`). A `sorry`
anywhere under a proof shows here as `sorryAx`.
-/

#expect_axioms Blanc.Lift.dispatch_rung
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.dispatch_ladder
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.DelegateSite.delegate_site_selector
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.DelegateSite.delegatecall_entrySelector
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.static_site_head
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.managerFrame_spawn_ne_multicall
  [propext, Classical.choice, Quot.sound]
