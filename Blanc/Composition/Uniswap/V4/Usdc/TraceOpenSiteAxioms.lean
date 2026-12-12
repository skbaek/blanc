import Blanc.Composition.Uniswap.V4.Usdc.TraceOpenSite
import AxiomAudit

/-! # Axiom audit for USDC TraceOpenSite -/

#expect_axioms Blanc.V4.Usdc.Trace.Codes.spawn [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Routed.outsideSpawnOps [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.Routed.outsideChild [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.OpenSite.next [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.OpenSite.enter [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.OpenSite.root [propext, Classical.choice, Quot.sound]
