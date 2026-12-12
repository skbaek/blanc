import Blanc.Composition.Uniswap.V4.Proof.WithdrawalPayoutKept
import AxiomAudit

/-! # Axiom audit for the payout keeping the position across outside calls -/

#expect_axioms Blanc.V4.Headline.Posm.code_size_ne []
#expect_axioms Blanc.V4.Headline.Lp.code_at_takeTransfer [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.sameBooks_of_callItem [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.callResult_of_settles [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.samePosition_of_state [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.transferKeeps_of_reached [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.etherTokenKeepSites_of_payments [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawal_payout_samePosition_any [propext, Classical.choice, Quot.sound]
