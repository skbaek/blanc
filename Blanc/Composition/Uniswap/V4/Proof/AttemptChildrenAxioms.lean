import Blanc.Composition.Uniswap.V4.Proof.AttemptChildren
import AxiomAudit

/-! # Axiom audit of the manager path and its prefixes -/

#expect_axioms Blanc.V4.Proof.call_in_attempt_body [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.call_of_attempt [propext, Classical.choice, Quot.sound]
