import Blanc.Chain.NonceBody
import AxiomAudit

/-! Exact axiom checks for recorded-body nonce and plain-account facts. -/

#expect_axioms Blanc.Chain.body_nonce_atLeast
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.body_nonceAdvancesOrPlain
  [propext, Classical.choice, Quot.sound]
