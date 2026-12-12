import Blanc.Composition.Uniswap.V4.Usdc.RuntimeFacts
import AxiomAudit

/-! # Exact axiom audit of the USDC frame guards -/

#expect_axioms Blanc.V4.Usdc.earlyDelegatesOnly [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.library_noStore [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.libraryPersists [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.v22Frame_not_selfdestruct [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.libraryOps [propext, Classical.choice, Quot.sound]
