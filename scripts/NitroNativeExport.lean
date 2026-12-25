import Blanc.NativePilot.Nitro.Native

/-! # Export of the native Nitro verifier

Prints the size, the block table and the runtime of the program in
`Blanc/NativePilot/Nitro/Native.lean`, then its creation code. This file is outside the library, so
no `#eval` is reachable from `Blanc.lean`. Run it with `lake env lean scripts/NitroNativeExport.lean`
after building `Blanc.NativePilot.Nitro.Native`. -/

namespace Blanc.NativePilot.NitroExport

open Blanc.NativePilot.Compiler Blanc.NativePilot.Blocks

private def toHex (bytes : Jaune.Bytes) : String :=
  String.ofList (bytes.flatMap fun v => (Jaune.UInt8.toHex v).toList)

/-- Print the linked runtime with the offset and jump header of each named block. -/
def exportProgram (key : String) (blocks : List Block) (hot : List String := []) : IO Unit := do
  let (names, prog) ← IO.ofExcept (link blocks hot)
  let some bytes := prog.compile | throw (IO.userError "native compiler rejected layout")
  if bytes.isEmpty || bytes.length > 24576 then
    throw (IO.userError s!"{key} runtime size {bytes.length} outside [1,24576]")
  IO.println s!"{key}_LEN={bytes.length}"
  for (name, pc, dest) in names.zip (solveTable prog.routines) do
    IO.println s!"{key}_BLOCK={name} {pc} {dest}"
  IO.println s!"{key}_HEX={toHex bytes}"

/-- Print a creation program, including its runtime data. -/
def exportCreation (key : String) (code : Except String Jaune.Bytes) : IO Unit := do
  let bytes ← IO.ofExcept code
  IO.println s!"{key}_LEN={bytes.length}"
  IO.println s!"{key}_HEX={toHex bytes}"

#eval exportProgram "NITRO" Nitro.runtime Nitro.hot
#eval exportCreation "NITRO_INIT" Nitro.initCode

end Blanc.NativePilot.NitroExport
