import Blanc.Composition.Uniswap.V4.Proof.IntegrityPermit2
import AxiomAudit

/-! # Exact axiom checks of the Permit2 forwarder rows -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.Permit2.permit2_operand
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.Permit2.permit2_spawn_recipient
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.permit2_frame_rules
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.other_entry_rules_of_initializePool
  [propext, Classical.choice, Quot.sound]
