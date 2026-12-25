import Blanc.NativePilot.Nitro.Input
import Blanc.NativePilot.Nitro.Modules
import Blanc.NativePilot.Nitro.Memory
import Blanc.NativePilot.Nitro.Math
import Blanc.NativePilot.Nitro.Entry
import Blanc.NativePilot.Nitro.Core

/-!
# Nitro proof entry program
-/

set_option compiler.extract_closed false

namespace Blanc.NativePilot.Nitro
open Blanc.NativePilot.Compiler Blanc.NativePilot.Compiler.Op Blanc.NativePilot.Blocks

/-- One image is the entry and does the work of every prover. Block order
    keeps terminal paths beside their operand and module updates. -/
def runtime : List Block := inlineReasons <|
  interfaceBlocks ++ machineBlocks ++ instructionBlocks ++
  -- [opcode]
  [b "execute" [
    ops[p 36, calldataload, p 160, shr], .jnz "raw",
    ops[dup 0, p 0x7fff, Op.lt], .jnz "wide.op",
    ops[dup 0, p 0x28, Op.gt], .jnz "core",
    ops[dup 0, p 0x41, Op.gt], .jnz "memory",
    ops[dup 0, p 0x45, Op.gt], .jnz "constant", .go "math"]] ++ wideBlocks ++
  readStackBlocks ++ valueBlocks ++ runningHashBlocks ++ coreDispatch ++ basicBlocks ++
  variableBlocks ++ leafBlocks ++ finalBlocks ++ callBlocks ++ memoryBlocks ++ mathBlocks ++
  modulePathBlocks ++ [hostDispatch] ++ inputBlocks ++ blobBlocks ++ messageBlocks ++
  globalBlocks ++ stateBlocks ++ coBlocks ++ moduleBlocks ++ outputs ++ appendBlocks ++
  indirectBlocks ++ readers ++ stackHashBlocks ++ frameBlocks ++ merkleBlocks ++
  switchStacks ++ exits

/-- The chains that start below offset 256, where a jump target takes one
    byte. The last one starts at 255 or just before. This order affects
    nothing but the layout. -/
def hot : List String := [
  "bounds", "arith", "pop.i32", "push", "reason.bad", "eof", "reason.wrong", "commit",
  "pop.int", "BAD_WINDOW_LENGTH", "stop", "bubble", "BAD_CALL_DATA", "reason", "pop",
  "global.index", "select", "move.in", "dirty", "word", "trap"]

def program : Except String ProgOpt := assemble runtime hot

private def initializer (n start : Nat) : List Block := grouped[
  b "init" [ops[callvalue], .jnz "refuse",
    ops[p n, dup 0, p start, p 0, codecopy, p 0], .halt .return_],
  b "refuse" [ops[p 0, p 0], .halt .revert]]

/-- Creation code. There are no constructor parameters and no storage. -/
def initCode : Except String Jaune.Bytes := do
  let code ← image runtime hot
  let n := code.length
  if n < 256 || n > 24576 then throw "invalid Nitro runtime size"
  let init ← image (initializer n (← image (initializer n 32)).length)
  return init ++ code

end Blanc.NativePilot.Nitro
