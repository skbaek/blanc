import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinSeeds
import AxiomAudit

/-! # Axiom audit for the withdrawal's words and the code it meets -/

#expect_axioms Blanc.V4.Lp.flipWordPos_aligned [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.withdrawalWords_mem [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.landing_code [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.managerInPlace_of_fresh [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Posm.code_not_delegation []
#expect_axioms Blanc.V4.Lp.posmInPlace_of_fresh [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.call_code_of_now [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.tokenAtCallback [propext, Classical.choice, Quot.sound]
