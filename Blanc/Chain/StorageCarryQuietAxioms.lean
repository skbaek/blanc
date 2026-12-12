import Blanc.Chain.StorageCarryQuiet
import AxiomAudit

/-! Exact dependencies of storage preservation through nested calls. -/

#expect_axioms Blanc.Chain.quiet_frame_carry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.ownFramesCarry_of_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.ownFramesQuietOrCarry_of_members [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.history_storage_carry_of_quiet_members [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.QuietFrame.spares [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.frame_carry_on [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.ownFramesCarry_on [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.frame_carry_writes [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.ownFramesCarry_writes [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.RespectsKeys.writes [propext, Classical.choice, Quot.sound]
