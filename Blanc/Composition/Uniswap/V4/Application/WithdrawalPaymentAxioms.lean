import Blanc.Composition.Uniswap.V4.Application.WithdrawalPayment
import AxiomAudit

#expect_axioms Blanc.V4.Headline.IsRun.unique [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.attempted_removal_of_kept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.MinimaMet.kept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Withdrawn.ether_of_minimum [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawalPays_of_call_trace [propext, Classical.choice, Quot.sound]
