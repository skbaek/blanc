import Blanc.Composition.Uniswap.V4.Exec.AcceptanceAmounts
import AxiomAudit

/-! # Exact amounts for the two currencies of transaction 115 -/

#expect_axioms Blanc.V4.Witness.Acceptance.amounts_at_removal [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Witness.Acceptance.both_payments_tx115 [propext, Classical.choice, Quot.sound]
