import Blanc.Uniswap.V4.Proof.WithdrawalJoinSubscribed
import AxiomAudit

/-! # Axiom audit for a subscribed position's withdrawal -/

#expect_axioms Blanc.V4.Headline.withdrawal_run_of_frame_books_any [propext, Classical.choice, Quot.sound]
