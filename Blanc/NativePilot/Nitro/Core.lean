import Blanc.NativePilot.Nitro.Commitments

/-!
# Control flow, frames, variables and table dispatch
-/

set_option compiler.extract_closed false

namespace Blanc.NativePilot.Nitro
open Blanc.NativePilot.Compiler Blanc.NativePilot.Compiler.Op Blanc.NativePilot.Blocks

def opTests (xs : List (Nat × String)) : List Part :=
  xs.flatMap fun (op, label) => [ops[dup 0, p op, eq], .jnz label]

/-- The Nitro opcodes from 0x8000 on. The first operand of most of
    them is an I32. Read it here, once for all of these. -/
def wideBlocks : List Block :=
  let first := [2, 4, 12, 0x10, 0x11, 0x20, 0x21, 0x23]
  grouped[
  b "wide.op" [
    ops[p 0x8000, swap 0, sub, p (first.foldl (fun n k => n + 2^k) 0), dup 1, shr,
        p 1, Op.and], .jnz "wide.int", ops[dup 0], .go "wide.sorted"],
  b "wide.int" [popInt, .go "wide.sorted"],
  b "wide.sorted" [ops[p 0x10, dup 2, Op.lt], .jnz "extended", .go "host"]]

def needFrame : List Part := [ops[p noFrame, mload], .jnz "BAD_WINDOW_LENGTH"]

def coreDispatch : List Block := grouped[
  -- Bits 0, 1, 3 and 4 stand for the opcodes 0x20, 0x21, 0x23 and 0x24.
  b "core" ([ops[p 0b11011, p 0x20, dup 2, sub, shr, p 1, Op.and], .jnz "variable"] ++ opTests [
    (0x0f,"return"), (0x10,"call"), (0x1a,"drop"), (0x11,"indirect"),
    (0x1b,"select"), (1,"commit")] ++ [ops[iszero], .jnz "trap", .go "INVALID_OPCODE"]),
  b "extended" (wideTests [
    (2,"init.frame"), (4,"jump.if"), (3,"jump"),
    (9,"cross"), (8,"dup"), (5,"move.in"), (6,"move.out"),
    (10,"caller.internal"), (11,"forward")] ++
    [ops[dup 1, p 12, xor], .jnz "INVALID_OPCODE", .go "cross.internal"]),
  gotoBlock "constant" [p 0x41, swap 0, sub, p (arg+24), mload, p 192, shr, swap 0] "push"]

def basicBlocks : List Block := grouped[
  b "drop" [.tail "pop" "pop" "commit"],
  b "dup" [.tail "pop" "pop.peek" "push"],
  b "select" [
    popInt, .invoke "pop", .invoke "pop",
    -- [type a, a, type b, b, selector]. The first value is deeper.
    ops[dup 4], .jnz "push", ops[pop, pop], .go "push"],
  b "move.in" [.invoke "pop", .tail "append" "append.internal" "commit"],
  b "move.out" [.tail "pop" "pop.internal" "push"],
  -- [condition]
  b "jump.if" [ops[iszero], .jnz "commit", .go "jump"],
  b "jump" [
    ops[p arg, mload, p 32, shr], .jnz "BAD_CALL_DATA",
    ops[p 4, p (arg+28), p pc, mcopy], .go "commit"],
  b "return" (needFrame ++ [
    -- The return value must be an internal reference below 2^96.
    ops[p 1, p noFrame, mstore, p frame, mload, p 88, shr, p 6, p 160, shl, xor], .jnz "trap",
    ops[p (frame+1), mload], .go "resume"]),
  -- [module, function and instruction index as one u96]
  gotoBlock "resume" [p 0, mstore, p 12, p 20, p modIdx, mcopy] "commit",
  b "init.frame" [
    -- [internals offset]. The caller module and return value lie below.
    -- Each write destroys only what a later one sets.
    .invoke "frame.digest", ops[p chain, mstore, p 0, p noFrame, mstore, p (callerBase-28), mstore],
    popInt, ops[p (callerMod-28), mstore],
    .invoke "pop", ops[p frame, mstore8, p (frame+1), mstore],
    .ops (put arg locals), .go "commit"]]

/-- Three pushes form a WAVM call frame. Preserve the return address and
    the selected caller pair before a call changes the program indices.
    `save` takes the module and the offset in the top bytes of a word and
    stores each word where these bytes end the value. The next value, or
    nothing, covers the rest. -/
def callBlocks : List Block := grouped[
  -- [return]
  b "save.caller" (needFrame ++ [ops[p callerBase, mload, p callerMod, mload], .go "save"]),
  gotoBlock "save.current" [p internals, mload, p modIdx, mload] "save",
  -- [module, internals offset, return]. The three values are the packed
  -- return address, the module and the offset.
  b "save" [
    ops[p vsp, mload, p 33, add, p 6, dup 1, mstore8],
    .ops packedPc, ops[dup 1, p 1, add, mstore, p 33, add, p 0, dup 1, mstore,
        -- [address of the second value, module, internals offset, return]
        swap 0, dup 1, p 29, add, mstore, p 33, add, p 0, dup 1, mstore,
        -- [address of the third value, internals offset, return]
        swap 0, dup 1, p 29, add, mstore, p vsp, mstore], .back "save"],
  b "call" [ops[p arg, mload, dup 0, p 32, shr], .jnz "BAD_CALL_DATA", .go "call.near"],
  -- [function]
  b "call.near" [.enter "save" "save.caller", .ops (u32 modIdx), .go "call.pair"],
  b "cross" [.tail "save" "save.current" "call.far"],
  b "forward" [.tail "save" "save.caller" "call.far"],
  b "call.far" ([ops[p arg, mload]] ++ check [dup 1, p 64, shr] "BAD_CROSS_MODULE_CALL_DATA" ++ [
    .go "call.set"]),
  -- [module and function index as one u64]
  gotoBlock "call.set" [p 32, shl] "resume",
  b "caller.internal" ([.enter "save" "save.current"] ++ needFrame ++ [
    .ops (u32 callerBase), ops[dup 0, iszero], .jnz "trap",
    ops[p arg, mload]] ++ check [dup 1, p 32, shr] "BAD_CALLER_INTERNAL_CALL_DATA" ++ [
    ops[add], .ops (u32 callerMod), .go "internal.offset"]),
  -- [module]
  b "cross.internal" [.enter "save" "save.current",
    -- The module proof destroys the argument word.
    ops[p (arg+28), mload, p 224, shr, dup 1, p cursor, mload, p 180, add],
    .enter "fold" "module.prove",
    ops[p modules, mload, xor], .jnz "CROSS_MODULE_INTERNAL_MODULES_ROOT",
    ops[pop], .ops (u32 internals), ops[add, swap 0], .go "internal.offset"],
  -- [module, function]
  b "internal.offset" [
    ops[dup 1, p 32, shr], .jnz "arith", .go "call.pair"],
  gotoBlock "call.pair" [p 32, shl, Op.or] "call.set"]

def variableBlocks : List Block := grouped[
  -- [opcode]. A quotient of one selects the globals, which need no
  -- frame. A remainder of one selects a write.
  b "variable" [
    ops[p 0x20, swap 0, sub, p 3, dup 1, Op.div, dup 0, iszero, p noFrame, mload, mul],
    .jnz "BAD_WINDOW_LENGTH",
    ops[p (globals-locals), mul, p locals, add, swap 0, p 3, swap 0, mod], .jnz "set",
    ops[p 0, p 0, swap 1], .go "value"],
  b "set" [.invoke "pop", .ops (valueHash ++ [p 1, swap 1]), .go "value"],
  -- [root address, new value hash, whether to write it]
  b "value" [
    ops[p cursor, mload], .enter "value.hash" "proof.value", .enter "fold" "fold.value",
    -- [root, next position, position, root address, new value hash, ...]
    ops[dup 3, mload, xor], .jnz "WRONG_MERKLE_ROOT",
    ops[dup 4], .jnz "value.write",
    ops[pop, dup 0, p 1, add, calldataload, swap 0, calldataload, p 0, byte],
    .go "push"],
  -- A local does not change the module, whose root then stays the same.
  b "value.write" [
    ops[swap 2], .enter "fold" "fold.value",
    ops[dup 3, mstore], .go "dirty"]]

/-- The table index, expected function type and element path are all
    independently bound before the call can change the frame. -/
def indirectBlocks : List Block := grouped[
  b "indirect" ([popInt, ops[p cursor, mload]] ++ reach 81 ++ [ops[swap 0]] ++
    check [p (domain "Call indirect:"), p 0, mstore, p 40, dup 2, p 32, calldatacopy,
      p 54, p 18, keccak256, p arg, mload, xor] "BAD_CALL_INDIRECT_DATA" ++ [
    ops[p (domain "Table:"), p 0, mstore, p 41, dup 1, p 40, add, p 32, calldatacopy,
        p 47, p 26, keccak256, dup 1, calldataload, p 192, shr, dup 3]]
    ++ foldPath "Table" ++ [
    -- [root, element position, table pointer, element path, element index]
    ops[p tables, mload, xor], .jnz "BAD_TABLES_ROOT",
    ops[dup 1, p 41, add, calldataload, p 192, shr, dup 4, Op.lt, iszero], .jnz "trap",
    ops[dup 0, p 32, add], .enter "value.hash" "proof.value",
    ops[p 64, mstore, dup 1, calldataload, p 32, mstore,
        p (domain "Table element:"), p 0, mstore, p 78, p 18, keccak256,
        dup 5, dup 2, p 33, add]] ++ foldPath "Table element" ++ [
    -- [root, end, value position, element position, table pointer, ...]
    ops[dup 4, p 49, add, calldataload, xor], .jnz "BAD_ELEMENTS_ROOT",
    ops[dup 2, calldataload, dup 4, p 8, add, calldataload, xor], .jnz "trap",
    ops[dup 1, calldataload, p 0, byte, dup 0, p 4, eq], .jnz "trap",
    ops[p 5, xor], .jnz "BAD_ELEM_TYPE",
    ops[dup 1, p 1, add, calldataload]] ++ check [dup 1, p 32, shr] "BAD_FUNC_REF_CONTENTS" ++ [
    .go "call.near"])]

end Blanc.NativePilot.Nitro
