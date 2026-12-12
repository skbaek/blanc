import Blanc.Uniswap.V4.Proof.AttemptChildren
import AxiomAudit

/-! # Axiom audit of the manager path and its prefixes -/

#expect_axioms Blanc.V4.Proof.call_of_attempt [propext, Classical.choice, Quot.sound]
