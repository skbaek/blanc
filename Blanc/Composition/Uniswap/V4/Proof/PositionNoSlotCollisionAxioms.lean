import Blanc.Composition.Uniswap.V4.Proof.PositionNoSlotCollision
import AxiomAudit

/-! # Exact axiom checks of the position's collision premise over its reads -/

#expect_axioms Blanc.V4.Headline.SlotsApart.mono
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.managerHashesApart_iff
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.noSlotCollision_of_positionSlotsApart
  [propext, Classical.choice, Quot.sound]
