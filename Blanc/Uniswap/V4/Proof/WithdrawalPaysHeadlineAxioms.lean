import Blanc.Uniswap.V4.Proof.WithdrawalPaysHeadline
import AxiomAudit

/-! # Axiom audit for `v4_withdrawal_pays` -/

#expect_axioms Blanc.V4.Headline.v4_withdrawal_pays [propext, Classical.choice, Quot.sound]
