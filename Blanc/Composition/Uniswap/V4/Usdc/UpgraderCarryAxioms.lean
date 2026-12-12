import Blanc.Composition.Uniswap.V4.Usdc.UpgraderCarry
import AxiomAudit

/-! # Axiom checks for the upgrader's root-level carry -/

#expect_axioms Blanc.V4.Usdc.UpgraderCarry.upgrader_root_carry
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderCarry.lifted_slots_carry
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderCarry.upgrader_root_spines
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderCarry.slotsInv_before
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.UpgraderCarry.arrayBound_of_spine
  [propext, Classical.choice, Quot.sound]
