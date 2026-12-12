import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallEtherPays
import AxiomAudit

/-! # Exact axiom checks of a plain recipient taking a call's ether payments -/

#expect_axioms Blanc.V4.Headline.etherPaysOut_of_plain_node [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.etherPays_of_behave_call [propext, Classical.choice, Quot.sound]
