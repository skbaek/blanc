import Blanc.Chain.PlaceDestruct
import AxiomAudit

/-! # Axiom checks for `SELFDESTRUCT` keeping storage -/

#expect_axioms Blanc.Chain.PlaceCarry.selfdestruct_storeAt
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.CallView.HaltAt.storage_kept_of_noStateGas
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.PlaceCarry.place_carry_frameD
  [propext, Classical.choice, Quot.sound]
