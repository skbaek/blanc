import Blanc.Composition.Uniswap.V4.Proof.IntegrityManagerSide
import Blanc.Composition.Uniswap.V4.Proof.IntegrityDelegates
import AxiomAudit

/-!
# The axioms the integrity carry's manager-side theorems reach

Each row fails this file's elaboration unless the named proof reaches exactly the axioms listed,
by the pinned Jaune's from-scratch walk (`#expect_axioms`, module `AxiomAudit`). A `sorry`
anywhere under a proof shows here as `sorryAx`. One row per theorem of unit U2 (D14, C3).
-/

#expect_axioms Blanc.Chain.CallView.did_call_site
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Lift.UniswapV4.PoolManager.callback_site_selector
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Lift.UniswapV4.PoolManager.static_site_selector
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Lift.UniswapV4.PoolManager.transfer_selector_ne_callback
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Lift.UniswapV4.PoolManager.hookCallback_selector_ne
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Lift.UniswapV4.PoolManager.managerFrame_callback_spawn
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.unlockSelectorW_toNat
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.frame_callsBackToUnlocker
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.managerCallbackStatement
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.positionStore_byPosm
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.posmDelegatesToSelf
  [propext, Classical.choice, Quot.sound]
