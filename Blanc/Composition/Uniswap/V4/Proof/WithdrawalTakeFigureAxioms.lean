import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTakeFigure
import AxiomAudit

/-! # Axiom checks for the take of the pair within its figure -/

#expect_axioms Blanc.V4.Lp.takePair_within_figure
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.pairTariffs_of_landing
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.takePairBodyGasAt_le_figure
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.takeTariffWithin_of_landing
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.pairTariffs_of_kept
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.warm_at_removalSite
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.pairTariffs_of_removal
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.pairFloor_le_tightRemoval
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.tightRemoval_le_removalFigure
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.etherTariffIn_ge
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.pairFloorAt_le_tightRemoval
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.tightFloor_le
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.modifyWithin_need
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.sendsAs_of_le
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.uniformFigure_le_walkFigure_of_subscribed
  [propext, Classical.choice, Quot.sound]
