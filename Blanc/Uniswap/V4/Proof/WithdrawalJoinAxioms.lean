import Blanc.Uniswap.V4.Proof.WithdrawalJoin
import AxiomAudit

/-! # Axiom audit for the withdrawal join -/

#expect_axioms Blanc.V4.Headline.withdrawal_join [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.noRequest_of_lockWord [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawal_returnsTo_of_run [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.returnsBack_of_item [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawal_join_of_frame [propext, Classical.choice, Quot.sound]
