import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallHeadline
import AxiomAudit

/-! # Exact axiom checks of the withdrawal made by a call -/

#expect_axioms Blanc.V4.Headline.Lp.ordered_of_call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawnIn_call_unsubscribed [propext, Classical.choice, Quot.sound]
