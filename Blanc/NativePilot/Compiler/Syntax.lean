import Jaune.FrameRun.Basic
import Jaune.FrameRun.Adequacy
import Blanc.Lift.GasReach

/-!
# Native Blanc compiler: program syntax and bytecode emitter

The source language of a program written in Blanc, its opcode encoding, and the
compiler from programs to runtime bytes.

The AST has four constructors:
* `Func.last o`      -- a halting EVM instruction (`STOP`, `RETURN`, `REVERT`, `SELFDESTRUCT`)
* `Func.next i f`    -- one `NextOp` (`PlainOp`, `MessageOp`, `PUSH0..PUSH32`, EIP-8024) then `f`
* `Func.branch f g`  -- `PUSH2 loc; JUMPI; <f>; JUMPDEST; <g>` (zero falls into `f`, nonzero jumps to `g`)
* `Func.call k`      -- static tail transfer `PUSH2 loc; JUMP` to table entry `k`

A `Prog` is `{ main : Func, aux : List Func }`. Each table entry is emitted prefixed by a
`JUMPDEST` byte. `Prog.compile` returns `Option Bytes`, rejecting forbidden EIP-8024 immediates,
out-of-range table indices, and `PUSH2` destination overflows (`loc ≥ 2^16`).
-/

namespace Blanc.NativePilot.Compiler

open Jaune

/-! ### Opcode byte encodings -/

def PlainOp.toUInt8 : PlainOp → UInt8
  | .add            => 0x01
  | .mul            => 0x02
  | .sub            => 0x03
  | .div            => 0x04
  | .sdiv           => 0x05
  | .mod            => 0x06
  | .smod           => 0x07
  | .addmod         => 0x08
  | .mulmod         => 0x09
  | .exp            => 0x0A
  | .signextend     => 0x0B
  | .lt             => 0x10
  | .gt             => 0x11
  | .slt            => 0x12
  | .sgt            => 0x13
  | .eq             => 0x14
  | .iszero         => 0x15
  | .and            => 0x16
  | .or             => 0x17
  | .xor            => 0x18
  | .not            => 0x19
  | .byte           => 0x1A
  | .shl            => 0x1B
  | .shr            => 0x1C
  | .sar            => 0x1D
  | .clz            => 0x1E
  | .keccak256      => 0x20
  | .address        => 0x30
  | .balance        => 0x31
  | .origin         => 0x32
  | .caller         => 0x33
  | .callvalue      => 0x34
  | .calldataload   => 0x35
  | .calldatasize   => 0x36
  | .calldatacopy   => 0x37
  | .codesize       => 0x38
  | .codecopy       => 0x39
  | .gasprice       => 0x3A
  | .extcodesize    => 0x3B
  | .extcodecopy    => 0x3C
  | .returndatasize => 0x3D
  | .returndatacopy => 0x3E
  | .extcodehash    => 0x3F
  | .blockhash      => 0x40
  | .coinbase       => 0x41
  | .timestamp      => 0x42
  | .number         => 0x43
  | .prevrandao     => 0x44
  | .gaslimit       => 0x45
  | .chainid        => 0x46
  | .selfbalance    => 0x47
  | .basefee        => 0x48
  | .blobhash       => 0x49
  | .blobbasefee    => 0x4A
  | .slotnum        => 0x4B
  | .pop            => 0x50
  | .mload          => 0x51
  | .mstore         => 0x52
  | .mstore8        => 0x53
  | .sload          => 0x54
  | .sstore         => 0x55
  | .pc             => 0x58
  | .msize          => 0x59
  | .gas            => 0x5A
  | .tload          => 0x5C
  | .tstore         => 0x5D
  | .mcopy          => 0x5E
  | .dup n          => 0x80 + n.val.toUInt8
  | .swap n         => 0x90 + n.val.toUInt8
  | .log n          => 0xA0 + n.val.toUInt8

def MessageOp.toUInt8 : MessageOp → UInt8
  | .create       => 0xF0
  | .call         => 0xF1
  | .callcode     => 0xF2
  | .delegatecall => 0xF4
  | .create2      => 0xF5
  | .staticcall   => 0xFA

def pushToB8 (bs : Bytes) : UInt8 := 0x5F + bs.length.toUInt8

def pushToB8L (bs : Bytes) : Bytes := pushToB8 bs :: bs

def NextOp.toBytes : NextOp → Bytes
  | .plain o    => [PlainOp.toUInt8 o]
  | .message o  => [MessageOp.toUInt8 o]
  | .push bs _  => pushToB8L bs
  | .dupn a     => [0xE6, a]
  | .swapn a    => [0xE7, a]
  | .exchange a => [0xE8, a]

/-- Reject EIP-8024 forbidden immediates (`0x5B..0x7F`) so every emitted byte obeys
the instruction-boundary invariant. -/
def NextOp.immAccepted : NextOp → Bool
  | .dupn a     => (decodeSingle a).isSome
  | .swapn a    => (decodeSingle a).isSome
  | .exchange a => (decodePair a).isSome
  | _           => true

/-! ### Encoding roundtrip lemmas against Jaune's decoder -/

theorem PlainOp.toOpClass_toUInt8 (o : PlainOp) : (PlainOp.toUInt8 o).toOpClass = .plain := by
  cases o with
  | dup n => revert n; decide
  | swap n => revert n; decide
  | log n => revert n; decide
  | _ => rfl

theorem PlainOp.toPlainOp_toUInt8 (o : PlainOp) : (PlainOp.toUInt8 o).toPlainOp = some o := by
  cases o with
  | dup n => revert n; decide
  | swap n => revert n; decide
  | log n => revert n; decide
  | _ => rfl

theorem PlainOp.toUInt8_ne_eip8024 (o : PlainOp) :
    PlainOp.toUInt8 o ≠ 0xE6 ∧ PlainOp.toUInt8 o ≠ 0xE7 ∧ PlainOp.toUInt8 o ≠ 0xE8 := by
  cases o with
  | dup n => revert n; decide
  | swap n => revert n; decide
  | log n => revert n; decide
  | _ => decide

theorem PlainOp.toUInt8_not_push (o : PlainOp) :
    (PlainOp.toUInt8 o).toNat < 96 ∨ 127 < (PlainOp.toUInt8 o).toNat := by
  cases o with
  | dup n => revert n; decide
  | swap n => revert n; decide
  | log n => revert n; decide
  | _ => decide

theorem MessageOp.toOpClass_toUInt8 (o : MessageOp) :
    (MessageOp.toUInt8 o).toOpClass = .message := by
  cases o <;> rfl

theorem MessageOp.toMessageOp_toUInt8 (o : MessageOp) :
    (MessageOp.toUInt8 o).toMessageOp = some o := by
  cases o <;> rfl

theorem MessageOp.toUInt8_not_push (o : MessageOp) :
    (MessageOp.toUInt8 o).toNat < 96 ∨ 127 < (MessageOp.toUInt8 o).toNat := by
  cases o <;> decide

theorem HaltOp.toUInt8_not_push (o : HaltOp) :
    o.toUInt8.toNat < 96 ∨ 127 < o.toUInt8.toNat := by
  cases o <;> decide

theorem JumpOp.toUInt8_not_push (o : JumpOp) :
    o.toUInt8.toNat < 96 ∨ 127 < o.toUInt8.toNat := by
  cases o <;> decide

theorem pushToB8_toNat {bs : Bytes} (hb : bs.length ≤ 32) :
    (pushToB8 bs).toNat = 95 + bs.length := by
  unfold pushToB8
  have h1 : (0x5F : UInt8).toNat = 95 := rfl
  have h2 : bs.length.toUInt8.toNat = bs.length % 256 := UInt8.toNat_ofNat'
  rw [UInt8.toNat_add, h1, h2]
  omega

theorem pushToB8_toOpClass {bs : Bytes} (hb : bs.length ≤ 32) :
    (pushToB8 bs).toOpClass = .push := by
  have hnat := pushToB8_toNat hb
  have hbyte : pushToB8 bs = UInt8.ofNat (95 + bs.length) := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (pushToB8 bs).toNat = (95 + bs.length) % 256
    rw [hnat, Nat.mod_eq_of_lt (by omega)]
  rw [hbyte]
  have hfin : ∀ n : Fin 33, (UInt8.ofNat (95 + n.val)).toOpClass = .push := by decide
  exact hfin ⟨bs.length, Nat.lt_succ_of_le hb⟩

theorem NextOp.length_toBytes (i : NextOp) : (NextOp.toBytes i).length = i.size := by
  cases i <;> rfl

/-! ### Structured program AST and compiler -/

inductive Func : Type
  | last   : HaltOp → Func
  | next   : NextOp → Func → Func
  | branch : Func → Func → Func
  | call   : Nat → Func

structure Prog : Type where
  main : Func
  aux  : List Func

abbrev Line : Type := List NextOp

def prepend : Line → Func → Func
  | [], f      => f
  | i :: is, f => .next i (prepend is f)

infixr:67 " +++ " => prepend

def Func.stop : Func := .last .stop
def Func.return_ : Func := .last .return_
def Func.revertRaw : Func := .last .revert

/-- Empty-data `REVERT` (`PUSH0; PUSH0; REVERT`). -/
def Func.revertEmpty : Func :=
  .next (.push [] (by decide)) (.next (.push [] (by decide)) (.last .revert))

/-! ### Convenient instruction constructors -/

namespace Op

/-- Minimal big-endian push of a `U256`: strips leading zero bytes (`0` emits `PUSH0`). -/
def pushU256 (w : U256) : NextOp :=
  let bs := w.toBytes.dropWhile (· == 0)
  .push bs (Nat.le_trans (List.length_dropWhile_le _ _) (Nat.le_of_eq (U256.length_toBytes w)))

/-- Exact-width push of explicit bytes (e.g. for reproducing padded `PUSH` immediates). -/
def pushBytes (bs : Bytes) (hb : bs.length ≤ 32 := by decide) : NextOp :=
  .push bs hb

abbrev add            : NextOp := .plain .add
abbrev mul            : NextOp := .plain .mul
abbrev sub            : NextOp := .plain .sub
abbrev div            : NextOp := .plain .div
abbrev sdiv           : NextOp := .plain .sdiv
abbrev mod            : NextOp := .plain .mod
abbrev smod           : NextOp := .plain .smod
abbrev addmod         : NextOp := .plain .addmod
abbrev mulmod         : NextOp := .plain .mulmod
abbrev exp            : NextOp := .plain .exp
abbrev signextend     : NextOp := .plain .signextend
abbrev lt             : NextOp := .plain .lt
abbrev gt             : NextOp := .plain .gt
abbrev slt            : NextOp := .plain .slt
abbrev sgt            : NextOp := .plain .sgt
abbrev eq             : NextOp := .plain .eq
abbrev iszero         : NextOp := .plain .iszero
abbrev and            : NextOp := .plain .and
abbrev or             : NextOp := .plain .or
abbrev xor            : NextOp := .plain .xor
abbrev not            : NextOp := .plain .not
abbrev byte           : NextOp := .plain .byte
abbrev shl            : NextOp := .plain .shl
abbrev shr            : NextOp := .plain .shr
abbrev sar            : NextOp := .plain .sar
abbrev keccak256      : NextOp := .plain .keccak256
abbrev address        : NextOp := .plain .address
abbrev balance        : NextOp := .plain .balance
abbrev origin         : NextOp := .plain .origin
abbrev caller         : NextOp := .plain .caller
abbrev callvalue      : NextOp := .plain .callvalue
abbrev calldataload   : NextOp := .plain .calldataload
abbrev calldatasize   : NextOp := .plain .calldatasize
abbrev calldatacopy   : NextOp := .plain .calldatacopy
abbrev codesize       : NextOp := .plain .codesize
abbrev codecopy       : NextOp := .plain .codecopy
abbrev returndatasize : NextOp := .plain .returndatasize
abbrev returndatacopy : NextOp := .plain .returndatacopy
abbrev timestamp      : NextOp := .plain .timestamp
abbrev pop            : NextOp := .plain .pop
abbrev mload          : NextOp := .plain .mload
abbrev mstore         : NextOp := .plain .mstore
abbrev mstore8        : NextOp := .plain .mstore8
abbrev sload          : NextOp := .plain .sload
abbrev sstore         : NextOp := .plain .sstore
abbrev gas            : NextOp := .plain .gas
abbrev tload          : NextOp := .plain .tload
abbrev tstore         : NextOp := .plain .tstore
abbrev mcopy          : NextOp := .plain .mcopy
abbrev dup (n : Fin 16)  : NextOp := .plain (.dup n)
abbrev swap (n : Fin 16) : NextOp := .plain (.swap n)
abbrev log (n : Fin 5)   : NextOp := .plain (.log n)
abbrev call           : NextOp := .message .call
abbrev staticcall     : NextOp := .message .staticcall
abbrev delegatecall   : NextOp := .message .delegatecall

end Op

/-! ### Program sizing, jump table, and bytecode emission -/

def compsize : Func → Nat
  | .last _     => 1
  | .next i p   => compsize p + (NextOp.toBytes i).length
  | .branch p q => compsize p + compsize q + 5
  | .call _     => 4

def table : Nat → List Func → List (Nat × Func)
  | _, []      => []
  | k, f :: fs => (k, f) :: table (k + compsize f + 1) fs

def Func.compile (l : List (Nat × Func)) (n : Nat) : Func → Option Bytes
  | .last o => pure [o.toUInt8]
  | .next i p => do
    guard (NextOp.immAccepted i)
    let p_bts ← Func.compile l (n + i.size) p
    pure (NextOp.toBytes i ++ p_bts)
  | .branch p q => do
    let pbs ← Func.compile l (n + 4) p
    let loc := n + pbs.length + 4
    guard (loc < 2 ^ 16)
    let qbs ← Func.compile l (loc + 1) q
    pure <|
      ([0x61] : Bytes) ++
      [(loc >>> 8).toUInt8, loc.toUInt8] ++
      [JumpOp.toUInt8 .jumpi] ++ pbs ++
      [JumpOp.toUInt8 .jumpdest] ++ qbs
  | .call k => do
    let (loc, _) ← l[k]?
    guard (loc < 2 ^ 16)
    pure <|
      ([0x61] : Bytes) ++
      [(loc >>> 8).toUInt8, loc.toUInt8] ++
      [JumpOp.toUInt8 .jump]

def Table.compile (l : List (Nat × Func)) : List (Nat × Func) → Option Bytes
  | [] => pure []
  | (n, p) :: nps => do
    let bs ← Func.compile l (n + 1) p
    let bss ← Table.compile l nps
    pure <| [JumpOp.toUInt8 .jumpdest] ++ bs ++ bss

def Prog.compile (p : Prog) : Option Bytes :=
  let t := table 0 (p.main :: p.aux)
  Table.compile t t

def Prog.compileByteArray (p : Prog) : Option ByteArray :=
  (Prog.compile p).map (fun bs => ByteArray.mk bs.toArray)

/-! ### Exact compiled-length invariants -/

theorem Func.length_compile {l n f bs} (h : Func.compile l n f = some bs) :
    bs.length = compsize f := by
  induction f generalizing n bs with
  | last o =>
    simp only [Func.compile, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | next i p ih =>
    simp only [Func.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨_, _, pbs, hp, rfl⟩
    simp only [List.length_append, ih hp, compsize]
    omega
  | branch p q ihp ihq =>
    simp only [Func.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨pbs, hp, _, _, qbs, hq, rfl⟩
    simp only [List.length_append, List.length_cons, List.length_nil, ihp hp, ihq hq, compsize]
    omega
  | call k =>
    simp only [Func.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨⟨loc, g⟩, _, _, _, rfl⟩
    rfl

theorem Table.compile_cons_eq_some {l n p l' bs}
    (h : Table.compile l ((n, p) :: l') = some bs) :
    ∃ cp cl',
      Func.compile l (n + 1) p = some cp ∧
      Table.compile l l' = some cl' ∧
      bs = [JumpOp.toUInt8 .jumpdest] ++ cp ++ cl' := by
  simp only [Table.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  rcases h with ⟨cp, hcp, cl', hcl, rfl⟩
  exact ⟨cp, cl', hcp, hcl, rfl⟩

/-- Every table entry's compiled slice sits at its declared offset inside `Table.compile`. -/
theorem table_entry_subslice {l : List (Nat × Func)} :
    ∀ {k : Nat} {fs : List Func} {bs : Bytes},
      Table.compile l (table k fs) = some bs →
      ∀ {idx : Nat} {loc : Nat} {f : Func}, (table k fs)[idx]? = some (loc, f) →
        ∃ pre cp post,
          Func.compile l (loc + 1) f = some cp ∧
          bs = pre ++ [JumpOp.toUInt8 .jumpdest] ++ cp ++ post ∧
          k + pre.length = loc := by
  intro k fs
  induction fs generalizing k with
  | nil =>
    intro bs _ idx loc f hget
    simp only [table, List.length_nil, not_lt_zero, not_false_eq_true, getElem?_neg,
        reduceCtorEq] at hget
  | cons g gs ih =>
    intro bs hcomp idx loc f hget
    obtain ⟨cp, cl', hcp, hcl, rfl⟩ := Table.compile_cons_eq_some hcomp
    cases idx with
    | zero =>
      simp only [table, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
      rcases hget with ⟨rfl, rfl⟩
      refine ⟨[], cp, cl', hcp, by simp only [List.cons_append, List.nil_append], by simp only [List.length_nil, add_zero]⟩
    | succ idx' =>
      simp only [table, List.getElem?_cons_succ] at hget
      obtain ⟨pre, cp', post, hcp', heq, hlen⟩ := ih hcl hget
      refine ⟨[JumpOp.toUInt8 .jumpdest] ++ cp ++ pre, cp', post, hcp', ?_, ?_⟩
      · rw [heq]; simp only [List.cons_append, List.nil_append, List.append_assoc]
      · have hlen_cp := Func.length_compile hcp
        simp only [List.length_append, List.length_cons, List.length_nil, hlen_cp]
        omega

/-- Two-byte big-endian encoding roundtrip for any `loc < 2^16`. -/
theorem toU256_push2_loc {loc : Nat} (h : loc < 2 ^ 16) :
    Bytes.toU256 [(loc >>> 8).toUInt8, loc.toUInt8] = loc.toU256 := by
  rw [Bytes.toU256_pair]
  have hhi : (loc >>> 8).toUInt8.toNat = loc / 256 := by
    rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have hlo : loc.toUInt8.toNat = loc % 256 := UInt8.toNat_ofNat'
  have hloc : loc.toU256 = ⟨⟨0, 0⟩, ⟨0, loc.toUInt64⟩⟩ := by
    unfold Nat.toU256 Nat.toU128
    have h1 : loc >>> 128 = 0 := Nat.shiftRight_eq_zero loc 128 (by omega)
    have h2 : loc >>> 64 = 0 := Nat.shiftRight_eq_zero loc 64 (by omega)
    rw [h1, h2]; rfl
  rw [hloc]
  apply Prod.ext; · rfl
  apply Prod.ext; · rfl
  apply UInt64.toNat.inj
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (8 : UInt64).toNat % 64 = 8 from rfl]
  rw [show ((loc >>> 8).toUInt8.toUInt64).toNat = (loc >>> 8).toUInt8.toNat from UInt8.toNat_toUInt64 _]
  rw [show (loc.toUInt8.toUInt64).toNat = loc.toUInt8.toNat from UInt8.toNat_toUInt64 _]
  rw [hhi, hlo, Nat.toUInt64, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := loc / 256 * 2 ^ 8) (b := 2 ^ 64) (by omega),
    Nat.mod_eq_of_lt (a := loc) (b := 2 ^ 64) (by omega)]
  rw [show loc / 256 * 2 ^ 8 = (loc / 256) <<< 8 from (Nat.shiftLeft_eq _ 8).symm]
  rw [← Nat.add_eq_or (n := 8) Nat.two_pow_dvd_shiftLeft (by omega), Nat.shiftLeft_eq]
  omega

/-- Stripping leading zero bytes preserves `Bytes.toU256`. -/
theorem pushU256_toU256 (w : U256) :
    Bytes.toU256 (w.toBytes.dropWhile (· == 0)) = w := by
  have h : ∀ xs : Bytes, Bytes.toU256 (xs.dropWhile (· == 0)) = Bytes.toU256 xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      by_cases hb : b = 0
      · subst hb
        simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte]
        rw [ih, Bytes.toU256_zero_cons]
      · have hne : (b == 0) = false := beq_false_of_ne hb
        simp only [List.dropWhile_cons, hne, Bool.false_eq_true, ↓reduceIte]
  rw [h, U256.toU256_toBytes]

end Blanc.NativePilot.Compiler
