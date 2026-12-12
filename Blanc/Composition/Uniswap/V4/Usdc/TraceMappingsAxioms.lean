import Blanc.Composition.Uniswap.V4.Usdc.TraceMappings
import AxiomAudit

/-! # Axiom audit for USDC TraceMappings -/

#expect_axioms Blanc.V4.Usdc.Trace.base_ne_balance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Covered.mapping [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.mint [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.delegated [propext, Classical.choice, Quot.sound]
