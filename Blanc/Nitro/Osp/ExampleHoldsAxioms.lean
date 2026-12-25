import AxiomAudit
import Blanc.Nitro.Osp.ExampleHolds

/-! # Exact axiom audit: the premises of the headlines hold together -/

#expect_axioms Blanc.Nitro.Example.complete_premises_hold
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Nitro.Example.sound_premises_hold
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Nitro.CompletePremises.enough
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Nitro.SoundPremises.enough
  [propext, Classical.choice, Quot.sound]
