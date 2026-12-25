import Blanc.NativePilot.Compiler.EvalTable
import Blanc.NativePilot.Nitro.CodeCheck

/-!
# The routines of the native Nitro verifier, by name

`Code.«x»` is the code of the block `x` after linking, `At.«x»` its index and `Lookup.«x»` the fact
that it is there (`Blanc/NativePilot/Compiler/EvalTable.lean`).
-/

namespace Blanc.NativePilot.Nitro

open Blanc.NativePilot.Compiler Blanc.NativePilot.Blocks

routine_table Blanc.NativePilot.Nitro := link runtime hot

/-- The linked program is the table. -/
theorem linked_routines : linked.routines = table := by
  have same : program = .ok ⟨table⟩ := by
    rw [program, assemble, link_table]
    rfl
  rw [program_eq] at same
  exact congrArg ProgOpt.routines (Except.ok.inj same)

end Blanc.NativePilot.Nitro
