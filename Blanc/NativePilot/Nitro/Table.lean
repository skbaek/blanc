import Blanc.NativePilot.Compiler.EvalTable
import Blanc.NativePilot.Nitro.CodeCheck

/-!
# The routines of the native Nitro verifier, by name

`Code.«x»` is the code of the block `x` after linking, `At.«x»` its index and `Lookup.«x»` the fact
that it is there; `Tree.«x»` is the same code as a lifted tree and `Back.«x»` the part of it that
goes back to the callers (`Blanc/NativePilot/Compiler/EvalTable.lean`).

Nothing here is a generated file that could go stale. The command links the program anew, and the
kernel checks the literals against the program itself: `linked_routines` says that `table` is the
program that `compile_linked` ties to the published bytes, `trees_fit` that the trees do what the
table does.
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
