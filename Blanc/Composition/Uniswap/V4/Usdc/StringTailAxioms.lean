import Blanc.Composition.Uniswap.V4.Usdc.StringTail
import AxiomAudit

#expect_axioms Blanc.V4.Usdc.stringTail_store_preserves [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.stringTail_slot_bounds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.stringTail_store_keeps_wiring [propext, Classical.choice, Quot.sound]
