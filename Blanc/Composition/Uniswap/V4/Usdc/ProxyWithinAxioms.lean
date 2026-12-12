import Blanc.Composition.Uniswap.V4.Usdc.ProxyWithin
import AxiomAudit

/-! Exact dependencies of the retained USDC transfer bound. -/

#expect_axioms Blanc.V4.Usdc.ProxyWithin.delegateCount [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.ProxyWithin.delegateWithin [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.ProxyWithin.proxyWithin [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.ProxyWithin.ranAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.ProxyWithin.doneAt [propext, Classical.choice, Quot.sound]
