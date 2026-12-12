import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallJoin
import AxiomAudit

/-! # Exact axiom checks of the withdrawal join for a call -/

#expect_axioms Blanc.V4.Headline.Lp.returnsBack_of_spawn [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawal_join_of_call_frame [propext, Classical.choice, Quot.sound]
