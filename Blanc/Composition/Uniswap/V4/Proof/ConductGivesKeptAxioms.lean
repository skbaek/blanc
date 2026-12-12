import Blanc.Composition.Uniswap.V4.Proof.ConductGivesKept
import AxiomAudit

/-! # Exact axiom checks of the conduct connectors, assembled from the carry over the owner's side's calls -/

#expect_axioms Blanc.V4.Proof.keptBy_of_kSeen [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.keptCall_of_rebased [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.StrangerIn.rebase [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.CarryHypsW.rebase [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.CarryFrmW.rebase [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.CarryFrmW.keptCall_ran [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.CarryFrmW.keptCall_done [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.keptCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.keptCarry_frame [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.keptRootStep [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.keptRootRule [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.blockKeptCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_conduct_gives_kept_proved [propext, Classical.choice, Quot.sound]
