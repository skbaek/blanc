import Blanc.Composition.Uniswap.V4.Exec.AcceptancePayment
import AxiomAudit

#expect_axioms Blanc.V4.Witness.Acceptance.figure_of_landing_reads [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Witness.Acceptance.reading_of_slots [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Witness.Acceptance.sends_tx115 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Witness.Acceptance.payment_tx115 [propext, Classical.choice, Quot.sound]
