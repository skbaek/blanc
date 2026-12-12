import Blanc.Composition.Uniswap.V4.Proof.WithdrawalAddrWarm
import AxiomAudit

/-! # Axiom audit for address warmth at the withdrawal's two inner calls -/

#expect_axioms Blanc.V4.Lp.posm_warm_at_entry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.posm_warm_at_visits [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.posm_warm_at_frames [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.warm_at_child_entry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.manager_warm_at_unlock_entry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.manager_warm_at_callback_entry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.managerWord_warm_at_callback_entry [propext, Classical.choice, Quot.sound]
