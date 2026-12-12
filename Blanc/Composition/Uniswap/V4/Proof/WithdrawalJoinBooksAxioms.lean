import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinBooks
import AxiomAudit

/-! # Axiom audit for the books where a withdrawal's transaction call starts -/

#expect_axioms Blanc.V4.Lp.tload_callbackWorld [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.TokenState.callbackWorld [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.TokenState.congr [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.positionWords_congr [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.joinBooks_of_landing [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.joinSeeds_of_tracked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.currencies_ordered_of_relOn [propext, Classical.choice, Quot.sound]
