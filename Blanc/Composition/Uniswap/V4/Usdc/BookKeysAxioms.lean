import Blanc.Composition.Uniswap.V4.Usdc.BookKeys
import AxiomAudit

/-! Proxy storage separation. -/

#expect_axioms Blanc.V4.Usdc.BookKey.outsideProxy [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.proxy_spares_books [propext, Classical.choice, Quot.sound]
