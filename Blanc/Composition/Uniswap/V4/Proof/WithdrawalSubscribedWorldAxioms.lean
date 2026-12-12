import Blanc.Composition.Uniswap.V4.Proof.WithdrawalSubscribedWorld
import AxiomAudit

/-! # Axiom audit for the world a subscribed withdrawal's removal leg starts in -/

#expect_axioms Blanc.V4.Lp.firstLeg_kept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.firstLeg_parts_of [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.firstLeg_parts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.firstLeg_code [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.legJoinPremises_of [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.joinPremises_at_notified [propext, Classical.choice, Quot.sound]
