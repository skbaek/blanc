import Blanc.Chain.NonceRun
import AxiomAudit

/-! Exact axiom checks for the nonce bound through raw exits and tried calls. -/

#expect_axioms Blanc.Chain.frame_raw_nonce_atLeast
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.tried_starts_nonce_atLeast
  [propext, Classical.choice, Quot.sound]
