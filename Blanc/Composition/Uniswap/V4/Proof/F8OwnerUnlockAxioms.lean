import Blanc.Composition.Uniswap.V4.Proof.F8OwnerUnlock
import AxiomAudit

/-! # The manager's call to the position owner -/

#expect_axioms Blanc.V4.Lp.manager_unlock_for_owner [propext, Classical.choice, Quot.sound]
