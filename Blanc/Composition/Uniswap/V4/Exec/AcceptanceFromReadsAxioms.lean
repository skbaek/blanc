import Blanc.Composition.Uniswap.V4.Exec.AcceptanceFromReads
import AxiomAudit

/-! Transaction 115 payment from the common history, prefix and execution. -/

#expect_axioms Blanc.V4.Witness.Acceptance.payment_tx115_of_reads [propext, Classical.choice, Quot.sound]
