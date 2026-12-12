import Blanc.Composition.Uniswap.V4.Exec.AcceptanceFromCreation
import AxiomAudit

/-! # Transaction 115 and the suffix of the USDC history -/

#expect_axioms Blanc.V4.Witness.Acceptance.managerRuns_length [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Witness.Acceptance.managerRuns_numbered [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Witness.Acceptance.managerRuns_contracts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Witness.Acceptance.payment_tx115_of_creation [propext, Classical.choice, Quot.sound]
