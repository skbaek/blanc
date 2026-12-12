import Blanc.Composition.Uniswap.V4.Proof.AsAskedManagerSide
import AxiomAudit

/-! # Exact axiom check of the manager's side of an addition or removal -/

#expect_axioms Blanc.V4.Proof.liq_in_moments
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.managerSeeds_of_noSlotCollision [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.managerSeeds_of_positionSlotsApart
  [propext, Classical.choice, Quot.sound]
