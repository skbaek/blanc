import Blanc.Composition.Uniswap.V4.Usdc.PackedTransferFrame
import AxiomAudit

/-! Exact dependencies of V2.2 balance helpers and transfer effects. -/

#expect_axioms Blanc.V4.Headline.BalancesWithin.transfer [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawSpend.afterPayment [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.masked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.fits [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Store.balance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.read [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.query [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.write [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Store.other [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Transfer.ledger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Transfer.allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Supply.ledger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Supply.allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.transfer [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.directHandler [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.delegatedHandler [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.directResult [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.direct [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.delegated [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Delegated.ledger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Delegated.allowance [propext, Classical.choice, Quot.sound]
