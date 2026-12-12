import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanRequestCarry
import AxiomAudit

/-! # Exact axiom checks of the request carry (C2 U6, part 2b) -/

#expect_axioms Blanc.V4.Proof.ReqFrm.unlockSent [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ReqFrm.child [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.requestCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.requestCarryX [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.everywhere_inside [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.outsideCross [propext, Classical.choice, Quot.sound]
