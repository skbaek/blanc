import Blanc.Composition.Uniswap.V4.Proof.MintCarryAction
import AxiomAudit

/-! # Exact axiom checks of route Y over an action frame -/

#expect_axioms Blanc.V4.Proof.InWindow.succ [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.InWindow.of_noSpawn [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posm_spawn_caller [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.InWindow.ran [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.InWindow.done [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.InWindow.not_halt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.actionCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ActFrame.step_words [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ActFrame.stretch [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ActHyps.next [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.actDone [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.actHalt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.burnRemovesIn_of_all [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.actChild_caller [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.actChild_notUnlock [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.actRan [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.actionMint [propext, Classical.choice, Quot.sound]
