import Blanc.Uniswap.V4.Proof.WithdrawalJoin
import AxiomAudit

/-! # Axiom audit for the withdrawal join -/

#expect_axioms Blanc.V4.Headline.withdrawal_join [propext, Classical.choice, Quot.sound]
