import Blanc.Composition.Uniswap.V4.Proof.TokenBalanceBound
import AxiomAudit

/-! # Axiom audit for balance bounds on the accounts touched by a trace -/

#expect_axioms Blanc.Chain.Token.onAccounts_of_mem [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Token.onAccounts_of_not_mem [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.BalancesWithin.onAccounts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.BalancesWithin.balance_le [propext, Classical.choice, Quot.sound]
