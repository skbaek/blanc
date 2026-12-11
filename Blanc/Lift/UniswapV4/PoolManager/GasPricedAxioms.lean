import Blanc.Lift.UniswapV4.PoolManager.GasPricedTicks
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
  [propext, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.tb0Priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.tb4Priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.tb7Priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.ticks_walk_priced
  [propext, Classical.choice, Quot.sound]
