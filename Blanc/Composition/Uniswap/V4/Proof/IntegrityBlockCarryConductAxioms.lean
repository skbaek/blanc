import Blanc.Composition.Uniswap.V4.Proof.IntegrityBlockCarryConduct
import AxiomAudit

/-! # Exact axiom checks of the integrity carry over the owner's side's calls (conduct connector, step 3) -/

#expect_axioms Blanc.V4.Proof.PosmStepHypsW.next [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.CarryFrmW.posmHyps [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.CarryFrmW.descend [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.integrityCarryW [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.integrityCarryW_frame [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.keptByFrom_of_carryW [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.nobodyNewIn_of_carryW [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.leftTheSame_of_carryW [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.outsideCrossW [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.outsideCarryW [propext, Classical.choice, Quot.sound]
