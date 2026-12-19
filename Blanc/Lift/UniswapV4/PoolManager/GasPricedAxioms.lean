import Blanc.Lift.UniswapV4.PoolManager.GasPricedTicks
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityClear
import Blanc.Lift.UniswapV4.PoolManager.GasPricedCharges
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityAmounts
import AxiomAudit

/-!
# The axioms the manager walk's priced storage lemmas reach

Each row fails this file's elaboration unless the named proof reaches exactly the listed axioms,
by the pinned Jaune's from-scratch walk (`#expect_axioms`, module `AxiomAudit`). A `sorry`
anywhere under a proof shows here as `sorryAx`. The rows cover the storage pricing moves
(`GasWalkPriced.lean`) and the priced variants of the `modifyLiquidity` walk's stretches.
-/

#expect_axioms Blanc.Lift.Sh.raise
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Sh.lower
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.tickWord_ne_zero
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.tb0Priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.tb4Priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.tb7Priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.ticks_walk_priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.positionLoad_walk_priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.positionUpdate_walk_priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.clearTicks_walkPriced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.word_ne_zero_of_neg_fits
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.principal_inside_active_store_priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.tickFlagsChargePriced_add
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.to_inside_priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.to_position_priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.to_position_fees_priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.modifyCharges_priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.modifyCharge_inside_noClear
  []
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.position_fee0_entry_mark
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.position_fee1_entry_mark
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.position_fees_checkpoint_warm
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.position_fees_forward_priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.head_walk_mark
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.hb15_mark
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.flipTick_forward_priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.tickFlags_walk_priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.inside_to_first_branch_priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.principal_nonzero_route_priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.modifyCharge_branches
  []
