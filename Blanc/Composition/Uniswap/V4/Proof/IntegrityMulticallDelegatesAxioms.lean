import Blanc.Composition.Uniswap.V4.Proof.IntegrityMulticallDelegates
import AxiomAudit

/-!
# The axioms H-multi reaches (row B2h)

Each row fails this file's elaboration unless the named proof reaches exactly the axioms listed,
by the pinned Jaune's from-scratch walk (`#expect_axioms`, module `AxiomAudit`). A `sorry`
anywhere under a proof shows here as `sorryAx`.
-/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.MulticallData.delegatecall_spawn_calldata
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.MulticallData.Ahead.delegatecall
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.MulticallData.read_copy
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.MulticallData.fillLoop
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.MulticallData.mainLoop
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.MulticallData.multicallFrame
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.bundle_elem0
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.bundle_elem1
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmMulticallDelegates
  [propext, Classical.choice, Quot.sound]
