import Blanc.NativePilot.Nitro.Code
import Blanc.NativePilot.Nitro.Native

/-!
# The native Nitro program links to its published bytes

The kernel evaluates the whole linker and compiler on `runtime`: name resolution, layout, the
jump-width passes and the emission of every routine. It compares the result with the literal
`code`. `run_code` then turns a run of the linked program into the result of Jaune's `Frame.run`
on a frame with these bytes.
-/

namespace Blanc.NativePilot.Nitro

open Jaune Blanc.NativePilot.Compiler Blanc.NativePilot.Blocks

/-- The one evaluation. Everything below follows from it without reducing the program again. -/
private theorem compiled : program.toOption.bind ProgOpt.compile = some code.data.toList := by
  decide +kernel

/-- The linked routines. -/
def linked : ProgOpt := program.toOption.getD ⟨[]⟩

/-- Linking succeeds. -/
theorem program_eq : program = .ok linked := (ok_of_compile compiled).1

/-- **The linked program compiles to the 6,215 published bytes.** -/
theorem compile_linked : linked.compile = some code.data.toList := (ok_of_compile compiled).2

/-- The assembler's image of the source blocks is the literal. -/
theorem image_runtime : image runtime hot = .ok code.data.toList :=
  image_of_compile (prog := linked) program_eq compile_linked

/-- **A run of the linked program is the run of the published bytes.** -/
theorem run_code {ctx : CallContext} {s : Frame.State} {out : Except Fault Frame.Exit}
    (hcode : ctx.code = code) (hrun : linked.RunExact ctx s (.exit out)) :
    Frame.run ⟨0, ctx, s⟩ = out :=
  ProgOpt.compile_run_eq compile_linked hcode hrun

end Blanc.NativePilot.Nitro
