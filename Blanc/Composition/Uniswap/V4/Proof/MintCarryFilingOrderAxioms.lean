import Blanc.Composition.Uniswap.V4.Proof.MintCarryFilingOrder
import AxiomAudit

/-! # Exact axiom checks for the pool key filing sequence -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMint.FilingAhead.start
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMint.FilingAhead.store
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.FiledCheck.checkedBefore [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.filingOrder [propext, Classical.choice, Quot.sound]
