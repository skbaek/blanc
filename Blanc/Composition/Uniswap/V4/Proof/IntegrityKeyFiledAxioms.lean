import Blanc.Composition.Uniswap.V4.Proof.IntegrityKeyFiled
import AxiomAudit

#expect_axioms Blanc.V4.Proof.keyFiled_of_poolKey [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.keyFiled_of_read [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.noSlotCollision_of_managerSlotsApart [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.spacing_ne_zero_of_read [propext, Classical.choice, Quot.sound]
