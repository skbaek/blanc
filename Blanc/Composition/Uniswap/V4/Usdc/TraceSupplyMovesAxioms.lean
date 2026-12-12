import Blanc.Composition.Uniswap.V4.Usdc.TraceSupplyMoves
import AxiomAudit

/-! Exact dependencies of the USDC V2.2 mint, burn, and blacklist write classifications. -/

#expect_axioms Blanc.V4.Usdc.Trace.mint_moves [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.burn_moves [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.blacklist_moves [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Trace.unblacklist_moves [propext, Classical.choice, Quot.sound]
