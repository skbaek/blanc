import Blanc.Uniswap.V4.Application.WithdrawalTrace
import AxiomAudit

#expect_axioms Blanc.V4.Headline.withdrawalConduct_of_call_trace [propext, Classical.choice, Quot.sound]
