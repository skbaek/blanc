import Blanc.Composition.Uniswap.V4.Usdc.HistoricalMembers
import AxiomAudit

/-! Dependencies of member identity, code size and separation from the proxy. -/

#expect_axioms Blanc.V4.Usdc.mainnetCodesOf []
#expect_axioms Blanc.V4.Usdc.mainnetMemberCodes [propext]
#expect_axioms Blanc.V4.Usdc.mainnetProxyApart [propext]
