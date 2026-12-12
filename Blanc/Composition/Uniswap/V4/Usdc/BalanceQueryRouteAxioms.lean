import Blanc.Composition.Uniswap.V4.Usdc.BalanceQueryRoute
import AxiomAudit

/-! Exact dependencies of the V2.2 balance-query route through the proxy. -/

#expect_axioms Blanc.V4.Usdc.BalanceQuery.proxy_route [propext, Classical.choice, Quot.sound]
