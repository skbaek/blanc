import Blanc.Composition.Uniswap.V4.Usdc.V2Accounting
import AxiomAudit

/-! All-selector mainnet USDC ledger coverage with the store-free rescue alternative. -/

#expect_axioms Blanc.V4.Usdc.Accounting.classify [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.mainnetLedger [propext, Classical.choice, Quot.sound]
