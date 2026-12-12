import Blanc.Composition.Uniswap.V4.Headline.WithdrawalTx
import AxiomAudit

/-!
# The axioms the withdrawal transaction's theorems reach

Each row fails this file's elaboration unless the named proof reaches exactly the axioms listed.
The check is the pinned Jaune's from-scratch walk (`#expect_axioms`, module `AxiomAudit`). A
`sorry` anywhere under a proof shows here as `sorryAx`.
-/

#expect_axioms Blanc.V4.Headline.Lp.withdrawalTx_feeMarket [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.withdrawalTx_carries [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.withdrawalIntrinsic_eq [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.contractCalls_eq [propext, Classical.choice, Quot.sound]
