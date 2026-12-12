import Blanc.Composition.Uniswap.V4.Usdc.TraceConduct
import AxiomAudit

/-! # Axiom audit for USDC TraceConduct -/

#expect_axioms Blanc.V4.Usdc.Trace.Usable.book_cases [propext, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Usable.single [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Usable.classify [propext, Classical.choice, Quot.sound]
