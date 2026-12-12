import Blanc.Chain.NonceRange
import AxiomAudit

/-! Exact axiom checks for nonce bounds and caller exclusion across recorded blocks. -/

#expect_axioms Blanc.Chain.body_nonceAdvancesOrPlain_roots
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.history_nonceAdvancesOrPlain
  [propext, Classical.choice, Quot.sound]
