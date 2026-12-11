import Blanc.Uniswap.V4.Proof.WithdrawalTxComposed
import AxiomAudit

/-! # Axiom audit for the withdrawal from the deterministic withdrawal transaction -/

#expect_axioms Blanc.V4.Headline.v4_withdrawn_of_tx [propext, Classical.choice, Quot.sound]
