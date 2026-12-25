import Blanc.NativePilot.Nitro.Commitments

/-!
# Nitro proof entry, authenticated instruction selection and final commitments
-/

set_option compiler.extract_closed false

namespace Blanc.NativePilot.Nitro
open Blanc.NativePilot.Compiler Blanc.NativePilot.Compiler.Op Blanc.NativePilot.Blocks

def stateBlocks : List Block := grouped[
  -- Hash the packed global state in its window.
  b "state.hash" [
    ops[p (domain "Global state:"), p state, mstore, p 93, p (state+19), keccak256, swap 0],
    .back "state.hash"],
  -- [return, calldata position] to [next position]
  b "state.open" (([ops[swap 0]] ++ reach 80) ++ [
    ops[swap 0, p 80, swap 0, p (state+32), calldatacopy], .invoke "state.hash",
    ops[p global, mload, xor], .jnz "BAD_GLOBAL_STATE", ops[swap 0], .back "state.open"])]

/-- The dispatcher and the two functions that only hash. The contract has no
    storage and no constructor parameter. -/
def interfaceBlocks : List Block := grouped[
  -- The selector tests lie further back, so that more of the frequent
  -- targets have one-byte addresses.
  b "entry" [ops[callvalue, iszero], .jnz "dispatch", .go "raw"],
  b "dispatch" [
    ops[p 0, calldataload, p 224, shr, dup 0, p 0xb5112fd2, eq], .jnz "prove",
    ops[dup 0, p 0x04997be4, eq], .jnz "start",
    ops[p 0xc39619c4, xor], .jnz "raw", .go "state"],
  b "start" [
    ops[p 68, calldatasize, Op.lt], .jnz "raw",
    ops[p 4, calldataload, p global, mstore, p 36, calldataload], .go "restart"],
  -- [modules root]. The initial stacks are constant. They contain
  -- (null,0,0) and the empty frame window, both on the main thread.
  gotoBlock "restart" [
    p modules, mstore, p 0, p modIdx, mstore, p 0, Op.not, p recovery, mstore, p 1, p 0,
    p 0x987734cd1a9302aa162a76078924fe7a57c6901dc97ecf621bce1214ae5a6fd2,
    p 0x371aa086f752ba8bec88e097c120154949441932e2c1340134b0500671c94254] "machine.hash",
  b "state" ([
    ops[p 164, calldatasize, Op.lt, p 132, calldataload, p 2, Op.lt, Op.or,
        p 68, calldataload, p 100, calldataload, Op.or, p 64, shr, Op.or], .jnz "raw",
    ops[p 132, calldataload]] ++ check [dup 1, iszero] "BAD_MACHINE_STATUS" ++ [
    ops[p 100, calldataload, p (state+80), mstore, p 68, calldataload, p (state+72), mstore,
        p 64, p 4, p (state+32), calldatacopy],
    .invoke "state.hash",
    -- The words above the last one stand for three digests.
    ops[p global, mstore, dup 0, dup 0, dup 0, dup 0, p status, mstore], .go "halted"])]

def machineBlocks : List Block := grouped[
  -- The proof is the last parameter. Its offset is relative to the first
  -- tuple element after the selector. Solidity accepts a noncanonical
  -- offset and trailing data. Bounded offsets and lengths cannot wrap, so
  -- one final comparison covers the length word and the data. Later bounds
  -- checks cover the status byte and the frame.
  b "prove" ([
    ops[p 196, calldatasize, Op.lt, p 164, calldataload,
        -- [offset, invalid]
        dup 0, p 4, add, calldataload, dup 1, dup 1, Op.or, p 64, shr,
        -- [invalid, length, offset, invalid]
        swap 1, p 36, add, swap 0, dup 1, add,
        dup 0, p stopAt, mstore, calldatasize, Op.lt, swap 0, swap 2,
        -- [invalid, invalid, invalid, start]
        Op.or, Op.or], .jnz "raw",
    ops[dup 0, calldataload, p 0, byte]] ++
    check [dup 1, p 2, Op.lt] "UNKNOWN_MACH_STATUS" ++ [
    ops[p status, mstore, p 1, add, p vbase], .invoke "read.stack",
    ops[p vsp, mstore, p 64, dup 1, p valueMulti, calldatacopy, p 64, add],
    .ops internalBase, .invoke "read.stack",
    -- Without a frame the last 73 bytes belong to the next fields.
    ops[p isp, mstore, p 106, dup 1, p chain, calldatacopy,
        p (chain+32), mload, p 0, byte, iszero, dup 0, p noFrame, mstore,
        -- [whether there is no frame, position]
        iszero, p 73, mul, add, p 33, add]] ++
    reach 172 ++ [
    ops[p 64, dup 2, p frameMulti, calldatacopy,
        p 108, dup 2, p 64, add, p global, calldatacopy, p 0],
    .go "running"]),
  b "before.check" [
    ops[p 132, calldataload, xor], .jnz "MACHINE_BEFORE_HASH",
    ops[p 100, calldataload, dup 0, Op.not, iszero], .jnz "arith",
    -- Step 2^43 - 1 is the barrier. It ends in an error.
    ops[p 0, Op.not, p 213, shr, eq], .jnz "error", .go "module"],
  -- [three digests, flag, cursor]. A finished prefix is one byte longer.
  b "halted" [
    ops[p status, mload,
        p (domain "Machine errored:"), dup 1, p 2, eq], .jnz "halt.end",
    ops[pop, p (domain "Machine finished:")], .go "halt.end"],
  b "halt.end" [
    ops[p (global-32), mstore, p (global-18), add, dup 0, p (global+32), sub, swap 0, keccak256,
        dup 4], .jnz "word",
    ops[dup 0, p 132, calldataload, xor], .jnz "MACHINE_BEFORE_HASH",
    ops[swap 4], .invoke "state.open",
    ops[swap 4, p status, mload, p 1, xor, p 100, calldataload, Op.or,
        p 4, calldataload, p (state+96), mload, p 192, shr, Op.lt, iszero, Op.or], .jnz "word",
    ops[p 68, calldataload], .go "restart"]]

def instructionBlocks : List Block := grouped[
  -- [cursor]. The mandatory path checks the complete fixed-size module.
  -- The position of the instruction list then stays on the stack.
  b "module" [
    ops[dup 0, p cursor, mstore], .ops (u32 modIdx), ops[swap 0, p 180, add,
        dup 0, p modPath, mstore], .enter "fold" "module.prove",
    ops[p modules, mload, xor], .jnz "MODULES_ROOT",
    -- The packed instruction list is exactly the suffix of its hash
    -- preimage. Copy the whole list once, then decode only the chosen op.
    ops[dup 0, calldataload, p 0, byte, p 34, mul, p 1, add,
        .plain .msize, p (domain "Instructions:"), dup 1, mstore,
        dup 1, dup 3, dup 2, p 32, add, calldatacopy,
        p 19, add, dup 1, p 13, add, swap 0, keccak256, swap 0, dup 2, add,
        p pc, mload, p 230, shr, swap 0, p (domain "Instruction")], .invoke "fold",
    ops[p 32, mstore, p (domain "Function:"), p 0, mstore, p 41, p 23, keccak256,
        swap 0], .ops (u32 funIdx), ops[swap 0, p (domain "Function")], .invoke "fold",
    ops[p functions, mload, xor], .jnz "BAD_FUNCTIONS_ROOT",
    ops[p cursor, mstore], .ops (u32 pc), ops[dup 0, p 63, Op.and, dup 2, calldataload, p 0, byte,
        dup 1, Op.lt, iszero], .jnz "bounds",
    ops[swap 0, p 1, add, dup 0, p 32, shr], .jnz "arith",
    ops[p 0, mstore, p 4, p 28, p pc, mcopy, p 34, mul, add, p 1, add, dup 0, p 2, add,
        calldataload, p arg, mstore, calldataload, p 240, shr],
    .go "execute"]]

/-- `commit` is the one way out of an instruction. It returns a terminal
    hash or the running machine hash. -/
def finalBlocks : List Block := grouped[
  -- A changed module climbs its Merkle path again.
  b "dirty" [
    .ops (u32 modIdx), ops[p modPath, mload], .tail "fold" "module.root" "set.modules"],
  gotoBlock "set.modules" [p modules, mstore] "commit",
  gotoBlock "commit" [p 1] "running",
  gotoBlock "finish" [p 1] "stop",
  gotoBlock "error" [p 2] "stop",
  gotoBlock "stop" [p status, mstore] "commit",
  -- An error on a cothread resumes the main thread at the recovery PC.
  b "trap" [
    ops[p recovery, mload, dup 0, Op.not, iszero], .jnz "error",
    .invoke "switch.stacks", ops[pop, dup 0, p 96, shr], .jnz "commit",
    ops[p 0, Op.not, p recovery, mstore], .go "resume"]]

/-- Exchange the active stacks for the inactive ones. Return a
    nonzero flag, and change nothing, if either one is missing. -/
def switchStacks : List Block := grouped[
  b "switch.stacks" [
    ops[p frameMulti, mload, Op.not, iszero, p valueMulti, mload, Op.not, iszero, Op.or,
        dup 0], .jnz "switch.end",
    ops[p vsp, mload, p vbase], .invoke "stack.hash",
    .ops (put valueMulti (vbase+1)),
    ops[p valueMulti, mstore, p vbase, p vsp, mstore], .invoke "frame.digest",
    .ops (put frameMulti chain),
    ops[p frameMulti, mstore, p 1, p noFrame, mstore], .go "switch.end"],
  b "switch.end" [ops[swap 0], .back "switch.stacks"]]

end Blanc.NativePilot.Nitro
