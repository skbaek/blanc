import Blanc.NativePilot.Compiler.Blocks

/-!
# Nitro machine layout and stack operations
-/

set_option compiler.extract_closed false

namespace Blanc.NativePilot.Nitro
open Blanc.NativePilot.Compiler Blanc.NativePilot.Compiler.Op Blanc.NativePilot.Blocks

/- EVM stack comments put the top word first. Hash preimages are built in
   the scratch space at zero, and all end by 0x80. The packed machine and
   module are hashed in place. The prefix and the digests of a machine
   take the end of the scratch space and the three words after it, which
   hold nothing before and after an instruction. -/
abbrev cursor := 0x70
/-- The busiest temporary word of a host operation. -/
abbrev temp := 0x90
abbrev arg := 0xb0
/- The end of the packed machine, as in the proof: the global state hash,
   three program indices of four bytes, the recovery PC and the modules
   root. -/
abbrev global := 0xd0
abbrev modIdx := global + 32
abbrev funIdx := global + 36
abbrev pc := global + 40
abbrev recovery := global + 44
abbrev modules := global + 76
/-- Temporary words of an operation, or a packed global state. -/
abbrev scratch := modules + 32
abbrev state := scratch
abbrev vsp := scratch + 128
abbrev isp := vsp + 32
abbrev ibase := vsp + 64
abbrev status := vsp + 96
/-- End of the proof in calldata. -/
abbrev stopAt := vsp + 128
abbrev leafIdx := vsp + 160
abbrev modPath := vsp + 192
/-- One if there is no top frame, zero if there is one. -/
abbrev noFrame := vsp + 224
abbrev valueMulti := vsp + 256
abbrev frameMulti := vsp + 320
/- The frame stack, packed as in the proof: the digest of the part below
   the top frame, the number of frames in the proof, and the top frame.
   This is the return value, the locals root, and the module and internals
   offset of the caller. -/
abbrev chain := vsp + 384
abbrev frame := chain + 33
abbrev locals := frame + 33
abbrev callerMod := frame + 65
abbrev callerBase := frame + 69
/- The executing module. A word for the prefix stands before either
   preimage. The memory has a size and a limit of eight bytes and a root.
   The module has a word for the memory digest after the globals root, and
   the internals offset of four bytes at the end. -/
abbrev size := frame + 108
abbrev maxSize := size + 8
abbrev memRoot := size + 16
abbrev globals := memRoot + 64
abbrev tables := globals + 64
abbrev functions := tables + 32
abbrev internals := tables + 96
/- A value has 33 bytes, the tag and the contents, as in the proof. At the
   base of a stack lie the invalid tag 32 and the digest of its unproved
   part. A stack pointer is the address of the top value. So an underflow
   needs no comparison of addresses. -/
abbrev vbase := internals + 32
abbrev mask32 := 0xffffffff

/-- Right-aligned ASCII domain separator for the packed Nitro hashes. -/
def domain (s : String) : Nat :=
  Jaune.Bytes.toNat s.toUTF8.data.toList

/-- [type,contents] to the WAVM value commitment. -/
def valueHash : Line :=
  [p (domain "Value:" * 256), add, p 0, mstore, p 32, mstore, p 39, p 25, keccak256]

/-- [position] to [position + n, position], within the proof. -/
def reach (n : Nat) : List Part :=
  [ops[dup 0, p n, add, dup 0, p stopAt, mload, Op.lt], .jnz "bounds"]

/-- Copy one word. -/
def put (src dst : Nat) : Line := [p src, mload, p dst, mstore]

/-- Read a field of four bytes. -/
def u32 (at_ : Nat) : Line := [p at_, mload, p 224, shr]

/-- Module, function and instruction index as one u96. -/
def packedPc : Line := [p modIdx, mload, p 160, shr]

private def reasons := [
  "UNKNOWN_MACH_STATUS", "BAD_VALUE_TYPE", "BAD_MACHINE_STATUS", "MACHINE_BEFORE_HASH",
  "MULTISTACK_NOSTACK_ACTIVE", "MULTISTACK_NOSTACK_MAIN", "BAD_GLOBAL_STATE",
  "MODULES_ROOT", "BAD_FUNCTIONS_ROOT", "PROOF_TOO_SHORT", "INVALID_OPCODE",
  "BAD_WINDOW_LENGTH",
  "BAD_EXTEND_SAME_TYPE_TYPE", "INVALID_REINTERPRET_TYPE", "BAD_STORE_TYPE",
  "WRONG_MEM_ROOT", "WRONG_MERKLE_ROOT", "BAD_CALL_DATA", "BAD_CROSS_MODULE_CALL_DATA",
  "BAD_CALLER_INTERNAL_CALL_DATA", "CROSS_MODULE_INTERNAL_MODULES_ROOT",
  "BAD_CALL_INDIRECT_DATA", "BAD_TABLES_ROOT", "BAD_ELEMENTS_ROOT", "BAD_FUNC_REF_CONTENTS",
  "BAD_ELEM_TYPE", "UNKNOWN_PREIMAGE_TYPE", "BAD_PREIMAGE", "UNKNOWN_PREIMAGE_PROOF",
  "KZG_PROOF_WRONG_HASH", "INVALID_KZG_PROOF", "KZG_PROOF_WRONG_Z", "UNKNOWN_INBOX_PROOF",
  "BAD_SEQINBOX_PROOF", "BAD_SEQINBOX_MESSAGE", "BAD_DELAYED_PROOF", "BAD_DELAYED_MESSAGE",
  "WRONG_ROOT_FOR_LEAF", "WRONG_LEAF", "WRONG_ROOT_FOR_ZERO", "WRONG_COTHREAD_EMPTY",
  "WRONG_COTHREAD_POP"]

/-- All the verifier's Solidity error strings use this alphabet. A letter
    or underscore is its digit plus 64. The zero digit is reserved so the
    length is implicit, and `decimals` corrects the four decimal digits. -/
private def alphabet := "?ABCDEFGHIJKLMNOPQRSTUVWXYZ2346_"
private def decimals : Nat :=
  alphabet.toList.zipIdx.foldl (fun n (c, k) =>
    256 * n + if k ≤ 26 then 0 else (c.toNat + 256 - 64 - k) % 256) 0

private def encoded (s : String) : Nat :=
  s.toList.foldr (fun c n => alphabet.toList.idxOf c + 32 * n) 0

/-- Common first words, each stored once. -/
private def prefixes := [("WRONG_", "reason.wrong"), ("UNKNOWN_", "reason.unknown"),
  ("BAD_", "reason.bad")]

/-- The encoding of a reason and the decoder entry that takes it. -/
private def rejection (s : String) : Nat × String :=
  if s.isEmpty || s.length > 51 || s.toList.any (fun c => !(alphabet.toList.drop 1).contains c) then
    -- Fail linking for an unencodable reason.
    (0, "reason.outside.alphabet")
  else match prefixes.find? (fun (w, _) => w.isPrefixOf s) with
    | some (w, label) => (encoded (s.drop w.length).toString, label)
    | none => (encoded s, "reason")

/-- Checks that nothing older than their own words follows on the stack.
    `commit` accepts any stack, so the encoded reason can stay there. -/
private def staying := [
  "UNKNOWN_INBOX_PROOF", "UNKNOWN_PREIMAGE_TYPE", "BAD_PREIMAGE", "KZG_PROOF_WRONG_HASH",
  "INVALID_KZG_PROOF", "KZG_PROOF_WRONG_Z", "BAD_SEQINBOX_PROOF", "BAD_SEQINBOX_MESSAGE",
  "BAD_DELAYED_PROOF", "BAD_DELAYED_MESSAGE"]

/-- Drop the encoded reason after a passed check, unless it may stay. -/
private def passed (s : String) : List Part :=
  if staying.contains s then [] else [ops[pop]]

/-- Reject if `cond` leaves a nonzero word. It runs above the encoded
    reason, which its DUP indices count. -/
def check (cond : Line) (s : String) : List Part :=
  let (code, label) := rejection s
  [ops[p code], .ops cond, .jnz label] ++ passed s

private def rejected (s : String) : Block :=
  let (code, label) := rejection s
  gotoBlock s [p code] label

/-- A reason with one check needs no block of its own. The check
    leaves the encoding under the jump. -/
def inlineReasons (bs : List Block) : List Block :=
  let uses := bs.flatMap fun x => x.body.filterMap fun
    | .jnz s | .go s => if reasons.contains s then some s else none
    | _ => none
  let single := reasons.filter fun s => uses.count s == 1
  bs.map fun x => b x.name (x.body.flatMap fun
    | .jnz s =>
      if single.contains s then
        let (code, label) := rejection s
        [ops[p code, swap 0], .jnz label] ++ passed s
      else [.jnz s]
    | part => [part])

/-- [width] to one of two reasons that differ in it. -/
private def intReason (narrow wide : String) : Line :=
  [p (encoded wide - encoded narrow), mul, p (encoded narrow), add]

/-- The internal stack starts above the value stack, with room for the
    three values that a call pushes and the word that ends them. -/
def internalBase : Line := [p 160, .plain .msize, add, dup 0, p ibase, mstore]

/-- One routine reads every operand. A width of zero or one selects
    I32 or I64, whose tag is also that number. -/
def readers : List Block := grouped[
  -- [return] to [type,contents]
  gotoBlock "pop.internal" [p isp] "pop.from",
  gotoBlock "pop" [p vsp] "pop.from",
  -- Read the top value and leave it there.
  gotoBlock "pop.peek" [p vsp, mload] "pop.at",
  -- [stack pointer slot,return]
  gotoBlock "pop.from" [dup 0, mload, swap 0, p 33, dup 2, sub, swap 0, mstore] "pop.at",
  -- [stack pointer,return]
  b "pop.at" [
    ops[dup 0, p 1, add, mload, swap 1, swap 0, mload, p 0, byte, dup 0, p 6, Op.lt], .jnz "arith",
    ops[swap 0], .back "pop"],
  gotoBlock "pop.i32" [p 0] "pop.int",
  gotoBlock "pop.i64" [p 1] "pop.int",
  -- [width,return] to [contents]
  b "pop.int" [.invoke "pop",
    ops[dup 2, xor], .jnz "not.int",
    ops[dup 0, p 32, dup 3, shl, shr], .jnz "bad.int",
    ops[swap 0, pop, swap 0], .back "pop.int"],
  -- [_,width]
  b "not.int" [ops[pop], .ops (intReason "NOT_I32" "NOT_I64"), .go "reason"],
  b "bad.int" [ops[pop], .ops (intReason "I32" "I64"), .go "reason.bad"]]

def popInt (wide : Bool := false) : Part :=
  .enter "pop.int" (if wide then "pop.i64" else "pop.i32")

/-- [first I32 operand, if any, wide opcode] -/
def wideTests (xs : List (Nat × String)) : List Part :=
  xs.flatMap fun (op, label) => [ops[dup 1, p op, eq], .jnz label]

def appendBlocks : List Block := grouped[
  gotoBlock "append.value" [p vsp] "append",
  gotoBlock "append.internal" [p isp] "append",
  b "append" [
    -- [stack pointer slot,return,type,contents]
    ops[dup 0, mload, p 33, add, dup 0, swap 1, mstore,
        -- [address of the new value, return, type, contents]
        swap 2, dup 3, p 1, add, mstore, swap 1, mstore8],
    .back "append"]]

/-- Every output passes through `push`. An I32 or I64 result
    is first reduced to its width, given by its type. -/
def outputs : List Block := grouped[
  -- [type,contents]. The float types have the widths of the integers.
  gotoBlock "push.int" [swap 0, p 1, p 32, dup 3, p 1, Op.and, shl, shl,
    swap 0, mod, swap 0] "push",
  gotoBlock "push.i32" [p 0] "push",
  b "push" [.tail "append" "append.value" "commit"],
  b "push.dirty" [ops[p 0], .tail "append" "append.value" "dirty"]]

def exits : List Block := grouped[
  b "word" [ops[p 0, mstore, p 32, p 0], .halt .return_],
  b "raw" [ops[p 0, p 0], .halt .revert],
  gotoBlock "arith" [p 17] "panic",
  gotoBlock "bounds" [p 50] "panic",
  gotoBlock "allocation" [p 65] "panic",
  b "panic" [ops[p 32, mstore, p 0x4e487b71, p 0, mstore, p 36, p 28], .halt .revert],
  gotoBlock "reason" [p 64, calldatasize, p 96, calldatacopy, p 96, swap 0] "reason.char",
  b "reason.char" [
    -- [digits, cursor]. Only rejected calls pay for decoding.
    ops[dup 0, p 31, Op.and, p decimals, dup 1, byte, add, p 64, add, dup 2, mstore8,
        p 5, shr, swap 0, p 1, add, swap 0, dup 0], .jnz "reason.char",
    ops[pop, p 96, dup 1, sub, p 64, mstore, p 128, Op.lt, p 5, shl,
        p 100, add, p 32, dup 0, mstore, p 0x08c379a0, p 0, mstore, p 28], .halt .revert],
  b "bubble" [ops[returndatasize, p 0, p 0, returndatacopy, returndatasize, p 0], .halt .revert]
  ] ++ prefixes.map (fun (w, label) =>
    gotoBlock label [p (5 * w.length), shl, p (encoded w), Op.or] "reason") ++
  reasons.map rejected

end Blanc.NativePilot.Nitro
