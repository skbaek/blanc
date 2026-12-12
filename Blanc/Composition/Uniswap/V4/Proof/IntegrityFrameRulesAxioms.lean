import Blanc.Composition.Uniswap.V4.Proof.IntegrityFrameRules
import AxiomAudit

/-! # Exact axiom audit of the assembled frame rules (rows B2a to B2h) -/

#expect_axioms Blanc.V4.Proof.posmFrameRules
  [propext, Classical.choice, Quot.sound]
