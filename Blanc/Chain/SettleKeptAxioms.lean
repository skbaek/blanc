import Blanc.Chain.SettleKept
import AxiomAudit

/-! # Axiom checks for the settlement of a contract absent from its root's deletion set -/

#expect_axioms Blanc.Chain.topLevel_settlement_code_notDeleting
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.op_account_settled
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.op_account_settled_eq
  [propext, Classical.choice, Quot.sound]
