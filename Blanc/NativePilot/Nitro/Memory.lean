import Blanc.NativePilot.Nitro.Commitments

/-!
# Paged linear memory and authenticated 32-byte leaves
-/

set_option compiler.extract_closed false

namespace Blanc.NativePilot.Nitro
open Blanc.NativePilot.Compiler Blanc.NativePilot.Compiler.Op Blanc.NativePilot.Blocks

/-- The leaf at the cursor and its sibling list stay in calldata. A
    writer reuses the index and path of the last check, and changes the
    module's memory commitment. -/
def leafBlocks : List Block := grouped[
  -- [return, pointer]. A host pointer denotes one whole aligned leaf.
  b "leaf.aligned" [
    ops[swap 0, dup 0, p 31, Op.and, dup 1, p 32, add, p size, mload, p 192, shr, Op.lt, Op.or], .jnz "trap", ops[p 5, shr, swap 0], .go "leaf.check"],
  -- [return, index] to [next position]
  b "leaf.check" [
    ops[swap 0, p leafIdx, mstore, p cursor, mload, calldataload], .invoke "leaf.root",
    ops[p memRoot, mload, xor], .jnz "WRONG_MEM_ROOT", ops[swap 0], .back "leaf.check"],
  -- [return, leaf]
  b "leaf.put" [
    ops[swap 0], .invoke "leaf.root", ops[p memRoot, mstore, pop], .back "leaf.put"],
  -- [return, leaf] to [root, next position]
  b "leaf.root" ([
    ops[swap 0, p 32, mstore, p (domain "Memory leaf:"), p 0, mstore, p 44, p 20, keccak256,
        p leafIdx, mload, p cursor, mload, p 32, add]]
    ++ foldPath "Memory" ++ [ops[swap 0, swap 1], .back "leaf.root"])]

/-- Read the four page-count bytes directly from the size. -/
private def pages : Line := u32 (size+2)

/-- One descriptor byte per contiguous load/store opcode in 0x28..0x3e.
    Bits 0..3 give the width less one. Bits 4..5 give the type. Bit 7 is
    set unless a load extends the sign. The four full-width operations
    come first in each row. -/
private def descriptors : Nat :=
  0x8397a3b700800181109011911393031723370001101113

def memoryBlocks : List Block := grouped[
  b "memory" [
    ops[dup 0, p 0x3f, eq], .jnz "pages",
    ops[p descriptors, p 31, dup 2, sub, byte, dup 0,
        -- [descriptor, descriptor, opcode]
        p 0x36, dup 3, sub, p 8, Op.lt], .jnz "access", .go "store"],
  gotoBlock "pages" pages "push.i32",
  -- [page count]
  b "grow" [.ops pages,
    ops[dup 0, swap 1, add, p maxSize, mload, p 192, shr, dup 1, Op.gt], .jnz "grow.fail",
    ops[p 16, shl, p 0, mstore, p 8, p 24, p size, mcopy], .go "push.dirty"],
  gotoBlock "grow.fail" [p mask32] "push.i32",
  b "store" [.invoke "pop",
    ops[dup 2, p 4, shr, xor], .jnz "BAD_STORE_TYPE", ops[swap 1, pop], .go "access"],
  -- [descriptor, value, opcode]. A load has no value. Growing the memory
  -- needs neither word.
  b "access" [popInt, ops[dup 3, p 0x40, eq], .jnz "grow",
    -- One addition decides whether argument + base + width overflows.
    ops[dup 1, p 15, Op.and, p 1, add, swap 0, dup 1, add,
        dup 0, p arg, mload, add, swap 0, dup 1, Op.lt], .jnz "arith",
    ops[dup 0, p size, mload, p 192, shr, Op.lt], .jnz "trap",
    -- [address, width, descriptor]
    ops[dup 1, swap 0, sub, dup 0, p 5, shr], .invoke "leaf.check",
    -- Prefetch the second leaf. No byte from it affects the answer
    -- until it is authenticated.
    ops[p cursor, mload, calldataload, p scratch, mstore,
        dup 0, calldataload, p (scratch+32), mstore,
        swap 0, p 31, Op.and, p scratch, add, dup 2, dup 1, add,
        dup 6, p 0x36, Op.gt], .jnz "load", .go "write"],
  -- [end, start, next leaf, width, descriptor, value, opcode], with
  -- buffer addresses
  b "load" [
    ops[dup 0, p (scratch+32), Op.lt, iszero], .jnz "load.bytes",
    ops[dup 2], .invoke "next.leaf", .go "load.bytes"],
  -- Accumulate little-endian bytes from the end to the start.
  gotoBlock "load.bytes" [p 0] "load.byte",
  b "load.byte" [
    ops[p 1, p 8, swap 2, sub, swap 1, shl, dup 1, mload, p 0, byte, Op.or,
        dup 2, dup 2, xor], .jnz "load.byte",
    ops[dup 5, p 0x8f, Op.and, signextend, dup 5, p 4, shr, p 3, Op.and], .go "push.int"],
  -- [return, next leaf]. Authenticate the leaf after the last one.
  b "next.leaf" [
    ops[swap 0, p cursor, mstore, p leafIdx, mload, p 1, add], .invoke "leaf.check",
    ops[pop], .back "next.leaf"],
  -- [end, start, next leaf, width, descriptor, value]
  b "write" [
    ops[dup 5, dup 2, mstore8, swap 4, p 8, shr, swap 4, swap 0, p 1, add, swap 0,
        dup 1, dup 1, xor], .jnz "write",
    -- Update the first root *before* validating the second sibling
    -- list. The latter is relative to the partially updated memory.
    ops[p scratch, mload], .invoke "leaf.put",
    ops[p (scratch+32), Op.lt, iszero], .jnz "dirty",
    ops[dup 1], .invoke "next.leaf",
    ops[p (scratch+32), mload], .tail "leaf.put" "leaf.put" "dirty"]]

end Blanc.NativePilot.Nitro
