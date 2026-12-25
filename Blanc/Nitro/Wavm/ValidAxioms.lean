import AxiomAudit
import Blanc.Nitro.Wavm.ValidExample
import Blanc.Nitro.Wavm.ValidKept

/-! # Exact axiom audit for valid WAVM programs -/

#expect_axioms Blanc.Nitro.Setting.start_typed
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Nitro.Machine.Typed.next
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Nitro.Setting.Reaches.typed
  [propext, Classical.choice, Quot.sound]
