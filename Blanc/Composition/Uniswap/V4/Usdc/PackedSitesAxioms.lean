import Blanc.Composition.Uniswap.V4.Usdc.PackedSites
import AxiomAudit

/-! Exact axiom dependencies of the exhaustive transfer store lists. -/

#expect_axioms Blanc.Lift.spine_sstores_perm [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.StoreSite.ne_of_key_ne [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Transfer.sites [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.TransferSites.cover [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.TransferSites.cover_with [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.directSites [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Delegated.cover [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.delegatedSites [propext, Classical.choice, Quot.sound]
