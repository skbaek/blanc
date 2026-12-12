import Blanc.Composition.Uniswap.V4.Proof.IntegrityInitializePool
import AxiomAudit

/-! # Exact axiom checks of the pool initializer row and B2g -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.InitializePool.initialize_spawn_selector
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.initializePool_frame_rules
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.other_entry_frame_rules
  [propext, Classical.choice, Quot.sound]
