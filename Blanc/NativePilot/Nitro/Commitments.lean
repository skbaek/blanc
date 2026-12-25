import Blanc.NativePilot.Nitro.State

/-!
# WAVM stack commitments and calldata Merkle folds
-/

set_option compiler.extract_closed false

namespace Blanc.NativePilot.Nitro
open Blanc.NativePilot.Compiler Blanc.NativePilot.Compiler.Op Blanc.NativePilot.Blocks

/-- [proof pointer, index, leaf] to [root, next pointer]. The proof
    pointer addresses the length byte of a sibling list. -/
def foldPath (kind : String) : List Part :=
  [ops[p (domain kind)], .invoke "fold"]

/-- The complete path must be present before any sibling is hashed.
    The prefix is the kind followed by the common bytes at 32..45. The
    two digests follow it, ordered by the current index bit. -/
def merkleBlocks : List Block := grouped[
  gotoBlock "fold.module" [p (domain "Module"), swap 0] "fold",
  gotoBlock "fold.value" [p arg, mload, swap 0, p cursor, mload, p 33, add, swap 0,
    p (domain "Value"), swap 0] "fold",
  b "fold" [
    -- [return, kind, c, i, h]. An ASCII capital has just one leading
    -- zero bit, so CLZ gives the offset of the first prefix byte.
    ops[p (domain " merkle tree:"), p 13, mstore, swap 0, dup 0, p 0, mstore,
        .plain .clz, p 3, shr, swap 1,
        dup 0, calldataload, p 0, byte, p 5, shl, swap 0, p 1, add, dup 0, swap 1, add,
        dup 0, p stopAt, mload, Op.lt], .jnz "bounds", .go "fold.test"],
  b "fold.step" [
    -- [end, c, return, start, i, h]
    ops[dup 4, p 5, shl, p 32, Op.and, dup 6, dup 1, p 45, add, mstore,
        dup 2, calldataload, swap 0, p 77, sub, mstore,
        swap 0, p 32, add, swap 0, swap 3, p 1, shr, swap 3,
        dup 3, p 109, sub, dup 4, keccak256, swap 5, pop],
    .go "fold.test"],
  b "fold.test" [
    ops[dup 1, dup 1, xor], .jnz "fold.step",
    ops[swap 4, swap 3], .jnz "PROOF_TOO_SHORT",
    ops[pop, swap 0, pop], .back "fold"]]

/-- The proof and memory hold a value stack in the same form, except that
    the base has a tag in memory and the length follows it in the proof. -/
def readStackBlocks : List Block := grouped[
  -- [return, base, position] to [stack pointer, next position]
  b "read.stack" [
    ops[p 32, dup 0, dup 3, mstore8, dup 3, dup 3, p 1, add, calldatacopy,
        swap 1, p 64, add, p 32, dup 1, sub, calldataload,
        -- [length, first value, base, return]
        dup 0, p 64, shr], .jnz "allocation",
    ops[p 33, mul, dup 1, dup 1, add,
        -- [end, size, first value, base, return]
        dup 0, p stopAt, mload, Op.lt], .jnz "bounds",
    ops[dup 1, dup 3, dup 5, p 33, add, calldatacopy,
        swap 2, add, swap 1, swap 0, pop, swap 1], .back "read.stack"]]

/-- The commitment of a value in memory, or in the proof. Its address stays
    below the result. Every tag up to the internal reference is valid. -/
def valueBlocks : List Block := grouped[
  -- [return, address] to [digest, address]
  gotoBlock "proof.value" [p 33, dup 2, p 32, calldatacopy] "value.end",
  gotoBlock "value.hash" [p 33, dup 2, p 32, mcopy] "value.end",
  b "value.end" [
    ops[p 32, mload, p 0, byte, p 6, Op.lt], .jnz "BAD_VALUE_TYPE",
    ops[p (domain "Value:"), p 0, mstore, p 39, p 26, keccak256, swap 0],
    .back "value.hash"]]

/-- [return, base, stack pointer] to the digest of a value stack. -/
def stackHashBlocks : List Block := grouped[
  b "stack.hash" [
    ops[dup 1, p 1, add, mload, swap 2, swap 1], .go "stack.test"],
  -- [pointer, return, stack pointer, digest]
  b "stack.value" [
    ops[p 33, add], .invoke "value.hash",
    ops[p 32, mstore, swap 2, p 64, mstore, p (domain "Value stack:"), p 0, mstore,
        p 76, p 20, keccak256, swap 2], .go "stack.test"],
  b "stack.test" [
    ops[dup 2, dup 1, xor], .jnz "stack.value",
    ops[pop, swap 0, pop], .back "stack.hash"]]

/-- A frame stack has one digest, whether or not it has a top frame. -/
def frameBlocks : List Block := grouped[
  -- [return] to [digest]
  b "frame.digest" [
    ops[p chain, mload, p noFrame, mload], .jnz "frame.end",
    ops[p frame], .invoke "value.hash",
    ops[p 32, mstore, pop, p 40, p locals, p 64, mcopy,
        p (domain "Stack frame:"), p 0, mstore, p 84, p 20, keccak256,
        p 32, mstore, p 64, mstore, p (domain "Stack frame stack:"), p 0, mstore,
        p 82, p 14, keccak256], .go "frame.end"],
  b "frame.end" [ops[swap 0], .back "frame.digest"]]

/-- The machine hash. The flag selects the before check (0) or the final
    return (1). Every tag is checked on the way, also for a machine that
    has stopped. -/
def runningHashBlocks : List Block := grouped[
  -- [return, active digest, address of (inactive digest, rest)]
  b "multistack" ([ops[swap 1, dup 0, p 32, add, mload, p 96, mstore, mload]] ++
    check [dup 2, Op.not, iszero] "MULTISTACK_NOSTACK_ACTIVE" ++
    -- Only a cothread requires the main thread to have a stack.
    [ops[p recovery, mload, Op.not]] ++
    check [dup 1, dup 3, Op.not, iszero, mul] "MULTISTACK_NOSTACK_MAIN" ++ [
    -- [nonzero on a cothread, inactive, active, return]. The
    -- main thread comes first in the preimage.
    ops[iszero, p 5, shl, swap 0, dup 1, p 32, add, mstore, p 64, sub, mstore,
        p (domain "multistack:"), p 0, mstore, p 107, p 21, keccak256,
        swap 0], .back "multistack"]),
  -- [flag]
  b "running" [
    ops[p isp, mload, p ibase, mload], .invoke "stack.hash",
    ops[p vsp, mload, p vbase], .invoke "stack.hash", .invoke "frame.digest",
    ops[p status, mload], .jnz "halted",
    ops[p frameMulti, swap 0], .invoke "multistack",
    ops[swap 0, p valueMulti, swap 0], .invoke "multistack", .go "machine.hash"],
  -- [value, frame and internal digest, flag]
  b "machine.hash" [
    ops[p (global-96), mstore, p (global-32), mstore, p (global-64), mstore,
        p (domain "Machine running:"), p (global-128), mstore,
        p 220, p (global-112), keccak256, swap 0], .jnz "word", .go "before.check"]]

/-- Authenticate the module at the cursor, or recommit to the current
    module contents, at a given index. [proof pointer, index] to
    [root, next pointer]. -/
def modulePathBlocks : List Block := grouped[
  -- The first copy also puts the globals root where a prefix will be.
  gotoBlock "module.prove" [
    p cursor, mload, dup 0, calldataload, p globals, mstore,
    p 80, dup 1, p (size-32), calldatacopy,
    p 100, swap 0, p 80, add, p tables, calldatacopy] "module.root",
  gotoBlock "module.root" [
    p (domain "Memory:"), p (size-32), mstore, p 55, p (size-7), keccak256, p (globals+32), mstore,
    p (domain "Module:"), p (globals-32), mstore, p 171, p (globals-7), keccak256,
    swap 2, swap 1, swap 0] "fold.module"]

end Blanc.NativePilot.Nitro
