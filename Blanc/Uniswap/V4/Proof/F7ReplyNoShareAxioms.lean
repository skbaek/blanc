import Blanc.Uniswap.V4.Proof.F7ReplyNoShare
import AxiomAudit

/-! # Exact axiom check of the reply when the hook takes no share -/

#expect_axioms Blanc.V4.Proof.f7_reply_noShare
  [propext, Classical.choice, Quot.sound]
