import Blanc.Composition.Uniswap.V4.Proof.WithdrawalSubscribedPosition
import AxiomAudit

/-! # Axiom audit for the position across a subscribed withdrawal's first leg -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe.reachKeeps_spawnAfter [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe.notify_start [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe.notify_toStopEnds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.mem_callsAmong_ownCalls_keeping [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.flagCleared_div [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Posm.tokenSlot_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.position_world2 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.unsubscribeSlots_apart [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.firstLeg_call_attempt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.positionKept_firstLeg [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.tried_call_ends [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.tried_call_after [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.callItemOf_wordsKept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.frame_spine_not_selfdestruct [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.notifyOurs_samePosition [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.tstore_other_transient [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.transientQuiet_finished [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.callItemOf_transientKept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.notifyOurs_noRequest [propext, Classical.choice, Quot.sound]
