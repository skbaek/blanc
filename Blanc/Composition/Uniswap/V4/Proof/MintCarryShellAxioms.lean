import Blanc.Composition.Uniswap.V4.Proof.MintCarryShell
import AxiomAudit

/-! # Exact axiom checks of route Y's request-shell carry -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.CallSites.modifyLiquidities_noStore
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.shell_noShell [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintCarryUnder [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modify_next [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.unlock_next [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modify_child [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.shellCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modifyShell_mintInv [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.request_of_rule [propext, Classical.choice, Quot.sound]
