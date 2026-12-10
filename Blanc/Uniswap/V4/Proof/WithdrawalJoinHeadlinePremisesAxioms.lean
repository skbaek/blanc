import Blanc.Uniswap.V4.Proof.WithdrawalJoinHeadlinePremises
import AxiomAudit

/-! # Axiom audit for the join's premises discharged from the headline's own premises -/

#expect_axioms Blanc.V4.Lp.landing_rootsOK [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.currencies_ordered_of_relOn [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.currencies_ordered_of_read [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.token_of_ordered [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.joinPremises_of_headline' [propext, Classical.choice, Quot.sound]
