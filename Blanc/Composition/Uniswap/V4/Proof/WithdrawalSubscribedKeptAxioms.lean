import Blanc.Composition.Uniswap.V4.Proof.WithdrawalSubscribedKept
import AxiomAudit

/-! # Axiom audit for what a subscribed withdrawal kept -/

#expect_axioms Blanc.Lift.UniswapV4.PoolManager.notifyUnsubscribe_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe.calls_tried_nil_of_noMessage [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe.notifyMade_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe.unsubscribe_runEnds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.selectedIn_unsubscribe [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.selectedIn_subscribed [propext, Classical.choice, Quot.sound]
