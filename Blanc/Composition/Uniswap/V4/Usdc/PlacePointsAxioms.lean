import Blanc.Composition.Uniswap.V4.Usdc.PlacePoints
import AxiomAudit

/-! # Axiom checks for USDC's point carry over a range of blocks -/

#expect_axioms Blanc.V4.Usdc.PlacePoints.rules_at_root
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.PlacePoints.guard_at_root
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.PlacePoints.usdc_place_points
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.PlacePoints.usdc_place_points_of_roots
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.PlacePoints.Root.rules_at_root
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.PlacePoints.Root.admin_stores
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.PlacePoints.UsdcPlaceInputs.home_call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.PlacePoints.Root.allTargets [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.PlacePoints.Root.prov_of_targets [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.PlacePoints.Root.wiring_store [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.PlacePoints.Root.usdc_child_to [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.PlacePoints.Root.frm_root_to [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.PlacePoints.Root.visits_with [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.PlacePoints.Root.visits_to [propext, Classical.choice, Quot.sound]
