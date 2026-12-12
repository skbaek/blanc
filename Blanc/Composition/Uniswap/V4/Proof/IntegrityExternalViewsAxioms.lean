import Blanc.Composition.Uniswap.V4.Proof.IntegrityExternalViews
import AxiomAudit

/-! # Exact axiom checks for integrity of the external-call view entries -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites.external_view_spine
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites.external_view_spawn
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites.tokenURI_spawn_recipient
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.tokenURI_frame_rules
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites.liquidityQuery_pred
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites.liquidityPacket_at_jump
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites.positionLiquidity_spawn_query
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.positionLiquidity_frame_rules
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.external_views_frame_rules
  [propext, Classical.choice, Quot.sound]
