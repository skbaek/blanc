import Blanc.NativePilot.Nitro.Memory

/-!
# Nitro globals, halt, cothread creation, resumption and recovery
-/

set_option compiler.extract_closed false

namespace Blanc.NativePilot.Nitro
open Blanc.NativePilot.Compiler Blanc.NativePilot.Compiler.Op Blanc.NativePilot.Blocks

def globalBlocks : List Block := grouped[
  -- [pointer, or a copy of the opcode without one, wide opcode]. All four
  -- opcodes read a field index. Only 0x13 has a value above it. It puts
  -- the value over a third copy, and the others have a word in its place.
  b "global.state" [
    ops[p cursor, mload], .invoke "state.open",
    ops[p cursor, mstore, dup 0, dup 2, p 0x13, xor], .jnz "global.index",
    popInt true, .go "global.index"],
  -- [value, pointer, wide opcode]
  b "global.index" [popInt, ops[dup 0, p 1, Op.lt], .jnz "trap",
    ops[dup 3, p 0x12, eq], .jnz "global.read64",
    ops[dup 3, p 0x13, eq], .jnz "global.write64", .go "global.bytes"],
  -- [index, value, pointer, wide opcode]
  gotoBlock "global.read64" [p 3, shl, p (state+96), add, mload, p 192, shr, p 1] "push",
  gotoBlock "global.write64" [
    swap 0, p 0, mstore, p 3, shl, p (state+96), add, p 24, p 8, swap 1, mcopy] "global.commit",
  b "global.bytes" [
    ops[p 5, shl, p (state+32), add, swap 1], .enter "leaf.check" "leaf.aligned",
    -- [next position, _, field, wide opcode]
    ops[pop, pop, dup 1, p 0x11, eq], .jnz "global.write",
    ops[mload], .tail "leaf.put" "leaf.put" "dirty"],
  gotoBlock "global.write" [p cursor, mload, calldataload, swap 0, mstore] "global.commit",
  b "global.commit" [.invoke "state.hash", ops[p global, mstore], .go "commit"]]

/-- Hash the pair (inactive digest, rest) whose address is the stack word
    at an index, and keep that word. -/
private def cothreadHash (index : Fin 16) : Line :=
  [p 64, dup (index+1), p 32, mcopy, p (domain "cothread:"), p 0, mstore, p 73, p 23, keccak256]

private def mainOnly : List Part :=
  [ops[p recovery, mload, Op.not], .jnz "trap"]

private def hasOther : List Part :=
  [ops[p frameMulti, mload, Op.not, iszero], .jnz "trap"]

def coBlocks : List Block := grouped[
  b "suspend" [
    -- [return, multistack address]
    ops[dup 1, mload, Op.not, iszero], .jnz "suspend.end",
    .ops (cothreadHash 1), ops[dup 2, p 32, add, mstore], .go "suspend.end"],
  b "suspend.end" [ops[swap 0, p 0, swap 0, mstore], .back "suspend"],
  b "new" (mainOnly ++ [
    ops[p frameMulti], .invoke "suspend", ops[p valueMulti], .invoke "suspend", .go "commit"]),
  b "remove" (mainOnly ++ hasOther ++ [
    ops[p valueMulti], .invoke "co.pop", ops[p frameMulti], .invoke "co.pop", .go "commit"]),
  -- [return, multistack address]. The address stays on the stack.
  b "co.pop" ([ops[p cursor, mload]] ++ reach 64 ++ [
    ops[p cursor, mstore,
        dup 2, p 32, add, mload, swap 0, p 64, swap 0, dup 4, calldatacopy,
        -- [old rest, return, multistack address], with the proposed pair in place
        dup 2, mload, Op.not, iszero], .jnz "co.empty",
    .ops (cothreadHash 2), ops[xor], .jnz "WRONG_COTHREAD_POP", .go "co.end"]),
  b "co.empty" [
    ops[dup 2, p 32, add, mload, Op.or], .jnz "WRONG_COTHREAD_EMPTY", .go "co.end"],
  b "co.end" [.back "co.pop"],
  b "switch" (hasOther ++ [
    ops[p arg, mload, dup 0, iszero], .jnz "switch.main"] ++ mainOnly ++ [
    -- Subtract one after the bounds check on the low u32.
    ops[p mask32, Op.and, dup 0], .ops (u32 pc), ops[add, dup 0, iszero,
        swap 0, p 32, shr, Op.or], .jnz "arith",
    .ops packedPc, ops[add, p 1, swap 0, sub], .go "switch.enter"]),
  b "switch.main" [
    ops[p recovery, mload, Op.not, iszero], .jnz "trap",
    ops[p 0, Op.not], .go "switch.enter"],
  b "switch.enter" [ops[p recovery, mstore], .invoke "switch.stacks",
    .jnz "trap", .go "commit"]]

def hostDispatch : Block :=
  b "host" ([
    ops[p 0x14, dup 2, Op.lt], .jnz "global.state"] ++ wideTests [
    (0x22,"finish"), (0x30,"new"), (0x31,"remove"), (0x32,"switch"), (0x23,"link"),
    (0x24,"last")] ++ [
    ops[p 0x20, dup 2, sub, p 1, Op.lt], .jnz "INVALID_OPCODE", .go "input"])

end Blanc.NativePilot.Nitro
