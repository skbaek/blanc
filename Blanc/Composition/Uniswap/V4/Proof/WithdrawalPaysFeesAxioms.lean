import Blanc.Composition.Uniswap.V4.Proof.WithdrawalPaysFees
import AxiomAudit

/-! # Axiom audit for what the withdrawal's removal is and what it is owed, from the reading -/

-- The removal where it starts (`WithdrawalRequestEnvelope`).
#expect_axioms Blanc.V4.Headline.Lp.position_of_state [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.liquidity_of_state [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.RemovalCallIs.of_liquidityCalls [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.RemovalCallIs.of_world [propext, Classical.choice, Quot.sound]
-- The removal among the moments, and the liquidity where it starts (`WithdrawalPaysRemoval`).
#expect_axioms Blanc.V4.Headline.calldataKey_modifyCalldata [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.RemovalCallIs.opOn [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.RemovalCallIs.mem_ops [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.removal_place_of_removalCallIs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.RemovalCallIs.liquidity_read [propext, Classical.choice, Quot.sound]
-- What the removal is owed (`WithdrawalPaysFees`).
#expect_axioms Blanc.V4.Headline.readsPoolIn_of_calls_nil [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.RemovalCallIs.paid_fees [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.paidFromReading_of_undisturbed [propext, Classical.choice, Quot.sound]
