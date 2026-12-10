import Blanc.Uniswap.V4.Proof.IntegrityMulticall
import AxiomAudit

/-! # Axiom checks for the position manager's message instructions and delegate target -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.message_opcode_cases
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.delegatecall_site_operand
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.MulticallSites.multicall_spine
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.MulticallSites.multicall_spawn
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.multicall_frame_rules
  [propext, Classical.choice, Quot.sound]
