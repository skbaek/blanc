import Blanc.Composition.Uniswap.V4.Proof.CallTriedReached
import AxiomAudit

/-! # Exact axiom checks of a call tried outside an account's frames, reached outside them -/

#expect_axioms Blanc.V4.Proof.keeping_if_succeeded [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callsTried_reached_aux [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callsTried_reached [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.triedInNext_reached [propext, Classical.choice, Quot.sound]
