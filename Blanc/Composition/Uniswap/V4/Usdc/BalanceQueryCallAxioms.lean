import Blanc.Composition.Uniswap.V4.Usdc.BalanceQueryCall
import AxiomAudit

/-! Exact dependencies of the retained USDC balance answers. -/

#expect_axioms Blanc.V4.Usdc.UpgraderConduct.selector_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.BalanceQuery.ranAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.BalanceQuery.doneAt [propext, Classical.choice, Quot.sound]
