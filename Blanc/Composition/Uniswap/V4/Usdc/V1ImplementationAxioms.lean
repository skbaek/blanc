import Blanc.Composition.Uniswap.V4.Usdc.V1Implementation
import AxiomAudit

/-! Exact audits for the supply walks and three V1 implementation statements. -/

#expect_axioms Blanc.V4.Usdc.mappingKeepsHash [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.mappingKeepsAllowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1Walk.storeAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1Walk.storeSupply [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1Walk.logTopics [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1Walk.callStack [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1Walk.stopAfter [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1SupplyEffect.ledger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1SupplyEffect.allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1QuotaEffect.ledger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1QuotaEffect.allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Mint_prefix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Burn_prefix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Mint_route [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Burn_route [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1_classified [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1_ledger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1_allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.invariant_of_local_frame [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1_keeps [propext, Classical.choice, Quot.sound]
