import Blanc.NativePilot.Nitro.Host

/-!
# Preimage, blob and inbox reads
-/

set_option compiler.extract_closed false

namespace Blanc.NativePilot.Nitro
open Blanc.NativePilot.Compiler Blanc.NativePilot.Compiler.Op Blanc.NativePilot.Blocks

private abbrev body := scratch
private abbrev bodyLen := temp
private abbrev offset := scratch + 32
private abbrev msgIdx := scratch + 64
private abbrev seqSel := 0x16bf5579
private abbrev delSel := 0xd5719dc2

/-- The message is copied to the end of memory. -/
private abbrev bufferAt := scratch + 96
private def buffer : Line := [p bufferAt, mload]

/-- Both instructions replace one leaf with the bytes at an offset in an
    authenticated message, and push the number of bytes inserted. -/
def inputBlocks : List Block := grouped[
  -- [offset, opcode]
  b "input" [ops[p offset, mstore], popInt,
    -- [pointer, opcode]
    ops[dup 1, p 1, Op.and], .jnz "inbox",
    ops[p offset, mload, p 31, Op.and], .jnz "trap", .go "input.body"],
  b "inbox" [popInt true,
    ops[dup 0, p msgIdx, mstore, p 4, calldataload, Op.gt, iszero,
        p arg, mload, iszero, Op.and], .jnz "trap", .go "input.body"],
  b "input.body" ([.enter "leaf.check" "leaf.aligned"] ++ reach 1 ++ [
    ops[swap 0, calldataload, p 0, byte], .jnz "input.unknown",
    ops[dup 0, p body, mstore, dup 0, p stopAt, mload, sub, dup 0, p bodyLen, mstore,
        swap 0, .plain .msize, dup 0, p bufferAt, mstore, calldatacopy, p 1, Op.and], .jnz "message",
    ops[p arg, mload, dup 0, iszero], .jnz "keccak",
    ops[dup 0, p 1, eq], .jnz "sha256",
    ops[p 2, xor], .jnz "UNKNOWN_PREIMAGE_TYPE", .go "blob"]),
  b "input.unknown" [ops[pop, p 1, Op.and], .jnz "UNKNOWN_INBOX_PROOF",
    .go "UNKNOWN_PREIMAGE_PROOF"],
  gotoBlock "keccak" ([p bodyLen, mload] ++ buffer ++ [keccak256]) "digest",
  b "sha256" [
    ops[p 32, p 0, p bodyLen, mload], .ops buffer,
    ops[p 2, gas, staticcall, iszero], .jnz "bubble", ops[p 0, mload], .go "digest"],
  b "digest" [
    ops[p cursor, mload, calldataload, xor], .jnz "BAD_PREIMAGE",
    ops[p offset, mload, p bodyLen, mload, Op.lt], .jnz "raw", .go "slice"],
  -- The old tail of a partial word must survive. A message may end
  -- before the offset, whereas an invalid preimage slice reverts.
  b "slice" [
    ops[p offset, mload, p bodyLen, mload, sub, dup 0, p 33, Op.gt], .jnz "slice.commit",
    .go "slice.full"],
  gotoBlock "slice.full" [p 32] "slice.commit",
  -- [number of bytes]
  b "slice.commit" [
    ops[p cursor, mload, calldataload, p 0, mstore,
        dup 0, p body, mload, p offset, mload, add, p 0, calldatacopy, p 0, mload],
    .invoke "leaf.put", .go "push.dirty"],
  gotoBlock "eof" [p 0] "push.i32"]

/- EIP-4844 point evaluation uses precompile 10. A successful call returns
   the number of field elements and the modulus, both fixed by the EIP. -/
/-- The primitive root of order 2^32 used by the original, to the power
    2^20. This is the generator of the 4096-element blob domain. -/
private def generator : Nat :=
  39033254847818212395286706435128746857159659164139250548781411570340225835782

def blobBlocks : List Block := grouped[
  b "blob" ([ops[p bodyLen, mload, p 32, Op.gt], .jnz "raw"] ++
    check [p body, mload, calldataload, p cursor, mload, calldataload, xor]
      "KZG_PROOF_WRONG_HASH" ++
    check ([p 64, p 0, p bodyLen, mload] ++ buffer ++ [p 10, gas, staticcall, iszero])
      "INVALID_KZG_PROOF" ++ [
    ops[p 32, mload, p offset, mload, p 17, shr], .jnz "eof",
    ops[p 1, p offset, mload, p 5, shr, p 4096, Op.or], .go "blob.bit"]),
  -- [remaining index bits below a sentinel, z, modulus]. The blob
  -- domain is in bit-reversed order, so the low index bit is the high
  -- bit of the exponent. Square and multiply from there.
  b "blob.bit" [
    ops[dup 2, dup 0, dup 3, dup 0, mulmod,
        dup 2, p 1, Op.and, p generator, exp, mulmod, swap 1, pop,
        p 1, shr, dup 0, p 1, xor], .jnz "blob.bit",
    ops[pop, p body, mload, p 32, add, calldataload, xor], .jnz "KZG_PROOF_WRONG_Z",
    ops[p 64, p offset, mstore, p 32], .go "slice.commit"]]

/-- [return, selector, count] to the accumulator over that many
    messages, which is zero for none. Propagate a failed call verbatim
    and reject a short ABI response. No bridge state is written. -/
private def bridgeBlocks : List Block := grouped[
  b "accumulator" [
    ops[swap 0, p 0, mstore, swap 0, dup 0, iszero], .jnz "accumulator.end",
    ops[p 1, swap 0, sub, p 32, mstore,
        p 32, p 0, p 36, p 28, p 36, calldataload, gas, staticcall, iszero], .jnz "bubble",
    ops[p 32, returndatasize, Op.lt], .jnz "raw", ops[p 0, mload], .go "accumulator.end"],
  b "accumulator.end" [ops[swap 0], .back "accumulator"]]

def messageBlocks : List Block :=
  bridgeBlocks ++ grouped[
  b "message" [
    ops[p arg, mload, dup 0, iszero], .jnz "sequencer", ops[p 1, xor], .jnz "trap",
    .go "delayed"],
  b "sequencer" (check [p bodyLen, mload, p 40, Op.gt] "BAD_SEQINBOX_PROOF" ++ [
    ops[p msgIdx, mload, p seqSel], .invoke "accumulator",
    ops[p body, mload, p 32, add, calldataload, p 192, shr, p delSel], .invoke "accumulator",
    ops[p 64, mstore, p 0, mstore, p bodyLen, mload], .ops buffer,
    ops[keccak256, p 32, mstore, p 96, p 0, keccak256,
        p msgIdx, mload, p 1, add, p seqSel], .invoke "accumulator",
    ops[xor], .jnz "BAD_SEQINBOX_MESSAGE", .go "message.slice"]),
  b "delayed" (check [p bodyLen, mload, p 113, Op.gt] "BAD_DELAYED_PROOF" ++ [
    ops[p msgIdx, mload, p delSel], .invoke "accumulator",
    -- Compress the sender to 20 bytes by moving the kind byte over the
    -- twelve padding bytes. Hash only the payload, then the packed header.
    .ops buffer,
    ops[dup 0, mload, p 0, byte, dup 1, p 12, add, mstore8,
        p 113, p bodyLen, mload, sub, dup 1, p 113, add, keccak256, dup 1, p 113, add, mstore,
        p 12, add, p 133, swap 0, keccak256, p 32, mstore, p 0, mstore, p 64, p 0, keccak256,
        p msgIdx, mload, p 1, add, p delSel], .invoke "accumulator",
    ops[xor], .jnz "BAD_DELAYED_MESSAGE", .go "message.slice"]),
  b "message.slice" [
    ops[p offset, mload, p bodyLen, mload, Op.lt], .jnz "eof", .go "slice"]]

end Blanc.NativePilot.Nitro
