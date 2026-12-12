import Blanc.Composition.Uniswap.V4.Usdc.V1Dispatch
import Blanc.Composition.Uniswap.V4.Usdc.AllowanceStore
import AxiomAudit

/-! Exact axiom checks for V1 selector coverage and allowance accounting. -/

#expect_axioms Blanc.Lift.mapPre_addr_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.WordStore.of_sstore [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.StorageQuiet.of_tree [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.StorageQuiet.revert [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.StorageQuiet.noStore [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.StorageQuiet.words [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1DispatchTo [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Passive_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Passive_words [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.AllowanceStore.identifies [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.AllowanceStore.changed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.AllowanceStore.keeps_zero [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.AllowanceStore.balance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.AllowanceStore.ledger [propext, Classical.choice, Quot.sound]
