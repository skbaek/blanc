import Blanc.Composition.Uniswap.V4.Proof.IntegrityOtherEntry
import AxiomAudit

/-! # Exact axiom checks of the receive and unknown-selector rows -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.FallbackDispatch.fallback_spine
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.fallback_frame_rules
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites.residual_entry_spine
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.other_entry_rules_of_residual
  [propext, Classical.choice, Quot.sound]
