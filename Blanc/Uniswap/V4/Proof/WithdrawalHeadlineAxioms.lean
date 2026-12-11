import Blanc.Uniswap.V4.Proof.WithdrawalHeadline
import AxiomAudit

/-! # Axiom audit for the withdrawal headline -/

#expect_axioms Blanc.V4.Proof.NoCallFromZeroThroughout.of_le [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.spanCodeFacts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.closedAndSame_of_pieces [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_withdraws [propext, Classical.choice, Quot.sound]
