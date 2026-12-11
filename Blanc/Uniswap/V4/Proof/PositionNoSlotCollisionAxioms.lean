import Blanc.Uniswap.V4.Proof.PositionNoSlotCollision
import AxiomAudit

/-! # Exact axiom checks of the position's collision premise over its reads -/

#expect_axioms Blanc.V4.Proof.slotsApart_mono
  [propext, Quot.sound]
#expect_axioms Blanc.V4.Proof.noSlotCollision_of_positionSlotsApart
  [propext, Classical.choice, Quot.sound]
