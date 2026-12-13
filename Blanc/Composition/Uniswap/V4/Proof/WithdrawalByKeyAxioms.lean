import Blanc.Composition.Uniswap.V4.Proof.WithdrawalByKey
import AxiomAudit

/-! # Axiom audit for withdrawal from a matching key -/

#expect_axioms Blanc.V4.Headline.Lp.exists_signsFor [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_withdrawal_by_key [propext, Classical.choice, Quot.sound]
