import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanCarry
import AxiomAudit

/-! # Exact axiom checks of the companion's carry over the span (C2 U6, part 3) -/

#expect_axioms Blanc.V4.Proof.spanGood [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.attemptGoodX [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.outsideCall_samePosition [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.spanCarry [propext, Classical.choice, Quot.sound]
