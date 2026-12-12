import Blanc.Composition.Uniswap.V4.Usdc.BalanceQueryRule
import AxiomAudit

/-! Exact dependencies of the packed read, committed implementation and proxy replies, and rule 7. -/

#expect_axioms Blanc.V4.Usdc.Packed.readWordMemory [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.BalanceQuery.implementation [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.BalanceQuery.proxy_reply [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.BalanceQuery.rule7 [propext, Classical.choice, Quot.sound]
