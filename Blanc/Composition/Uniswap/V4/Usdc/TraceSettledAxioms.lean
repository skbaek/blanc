import Blanc.Composition.Uniswap.V4.Usdc.TraceSettled
import AxiomAudit

/-! # Axiom audit for USDC TraceSettled -/

#expect_axioms Blanc.V4.Usdc.Trace.Current.readyEnd [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Current.coveredEnd [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Current.listed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Current.keeps [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.available_iff [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Current.usableEnd [propext, Classical.choice, Quot.sound]
