import Blanc.Composition.Uniswap.V4.Application.WithdrawalTrace
import AxiomAudit

#expect_axioms Blanc.V4.Headline.withdrawalConduct_of_call_trace [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawalPaysConduct_of_call_trace [propext, Classical.choice, Quot.sound]
