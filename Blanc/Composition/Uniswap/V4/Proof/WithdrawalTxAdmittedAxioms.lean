import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTxAdmitted
import AxiomAudit

/-!
# The axioms the withdrawal transaction's admission reaches

Each row fails this file's elaboration unless the named proof reaches exactly the axioms listed.
The check is the pinned Jaune's from-scratch walk (`#expect_axioms`, module `AxiomAudit`). A
`sorry` anywhere under a proof shows here as `sorryAx`.
-/

#expect_axioms Blanc.V4.Headline.Lp.withdrawalTx_validationSender [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.withdrawalTx_validate [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.withdrawalTx_check [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.withdrawalTx_admitted [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.coversGas_of_coversGasFor [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.sendsAs_of_sendsWith [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.sends_of_sendsWith [propext, Classical.choice, Quot.sound]
