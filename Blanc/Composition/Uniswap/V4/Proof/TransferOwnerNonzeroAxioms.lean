import Blanc.Composition.Uniswap.V4.Proof.TransferOwnerNonzero
import AxiomAudit

/-! # Exact axiom audit for W-T: a transfer stores only a nonzero owner (row B2c) -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.TransferWalk.transfer_frameOwner [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.transfer_entries_ownerNonzero [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.transferOwnerNonzero [propext, Classical.choice, Quot.sound]
