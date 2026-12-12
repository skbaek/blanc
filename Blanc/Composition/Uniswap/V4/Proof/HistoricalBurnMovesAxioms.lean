import Blanc.Composition.Uniswap.V4.Proof.HistoricalBurnDelta
import Blanc.Composition.Uniswap.V4.Proof.HistoricalBurnMoves
import AxiomAudit

/-! Exact axiom checks for the full debit between the burn's guard and the manager's return. -/

#expect_axioms Blanc.V4.Proof.burnDebit [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.burnLiquidity_kept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.burnLiquidityAsked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.burnRemovesAll [propext, Classical.choice, Quot.sound]
