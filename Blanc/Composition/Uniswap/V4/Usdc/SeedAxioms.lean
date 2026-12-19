import Blanc.Composition.Uniswap.V4.Usdc.Seed
import AxiomAudit

/-! # Exact axiom audit for USDC's seed at the end of block 6,307,509 -/

#expect_axioms Blanc.V4.Usdc.usdcSeedWords_slots
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.usdcSeedImpl_eq
  [propext, Classical.choice]
#expect_axioms Blanc.V4.Usdc.usdcSeedAdmin_eq
  [propext, Classical.choice]
#expect_axioms Blanc.V4.Usdc.balancePre_not_seed
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.allowancePre_not_seed
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.keccakN_not_seed
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.UsdcSeedAt.word_zero
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.usdc_seed_supply
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.usdc_seed_no_allowance
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.usdc_seed_balances_within
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.usdc_seed_well_formed
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.usdc_seed_wired
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.usdc_seed_storage_read
  [propext, Classical.choice, Quot.sound]
