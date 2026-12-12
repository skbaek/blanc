import Blanc.Composition.Uniswap.V4.Usdc.BookFrames
import AxiomAudit

/-! Storage effects of visited USDC frames. -/

#expect_axioms Blanc.V4.Usdc.Books.noAllowance_frame [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.covered_frame [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.frame_cases [propext, Classical.choice, Quot.sound]
