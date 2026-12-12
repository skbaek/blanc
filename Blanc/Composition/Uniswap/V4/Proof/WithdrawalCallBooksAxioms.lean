import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallBooks
import AxiomAudit

/-! # Exact axiom checks of the books where a withdrawal call starts -/

#expect_axioms Blanc.V4.Lp.joinBooks_of_reached [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.joinBooks_of_call [propext, Classical.choice, Quot.sound]
