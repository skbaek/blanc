import Blanc.Composition.Uniswap.V4.Usdc.V1ApproveFrame
import AxiomAudit

/-! Exact axiom checks for the V1 approval branch and shared write helpers. -/

#expect_axioms Blanc.Chain.hashSlot_zero [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.mapPre_length [propext]
#expect_axioms Blanc.V4.Usdc.V1Walk.hashPair [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1Walk.storeMapping [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1Walk.boolCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1Walk.Finishes.effect [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.mappingKeepsWiring [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Approve_prefix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Approve_stores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Approve_effect [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Approve_allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Approve_frame [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Approve_wiring [propext, Classical.choice, Quot.sound]
