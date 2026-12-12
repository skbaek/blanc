import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCommittedRemoval
import AxiomAudit

/-! # Axiom audit for the singleton committed removal -/

#expect_axioms Blanc.V4.Headline.committedRemoval_of_rows [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawalCallback_committedRemoval [propext, Classical.choice, Quot.sound]
