import Blanc.Lift.MemFacts
import Blanc.Lift.Quiet
import Jaune.WordBits
import Jaune.WordFacts

/-!
# Symbolic words, byte strings and memory

The data a symbolic execution of a straight block computes with (`Blanc/Lift/SymRun.lean`), and what
it means. Everything is evaluated by the kernel, so the data are small first-order trees and the
functions on them return `Bool`s and use `Nat` arithmetic.

* `Exp`: a word or a byte string. `Exp.den` reads it as a word, `Exp.str` as a string; one type
  carries both, so that a digest can hold the string it hashes. An address is always a word plus a
  constant, `plus b k`.
* `Env`: what the variables stand for, and the frame the block runs in.
* `Facts`: what is known of the variables. An order fact `(x, c, y)` says `x + c ≤ y`, a cap `(x, c)`
  says `x + c ≤ limit`, on natural numbers. Everything about heap objects is of this form: the object
  `p` of `c` bytes lies below the free pointer `y`. A capped address does not wrap around, and the
  memory never grows past `limit`.
* `Wr`: a write. A memory is described by the writes since the start of the block, newest first
  (`overlay`).
-/

namespace Blanc.Lift.Sym

open Jaune

/-! ## Words -/

/-- Word operations of two operands. -/
inductive Bin
  | eq | lt | gt | slt | sgt | and | or | xor | signextend | byte | add | sub | mul | div | sdiv
  | mod | smod | shl | shr | sar

def Bin.den : Bin → U256 → U256 → U256
  | .eq => U256.eqCheck
  | .lt => U256.ltCheck
  | .gt => U256.gtCheck
  | .slt => U256.sltCheck
  | .sgt => U256.sgtCheck
  | .and => U256.and
  | .or => U256.or
  | .xor => U256.xor
  | .signextend => U256.signextend
  | .byte => fun x y => (List.getD y.toBytes x.toNat 0).toU256
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .sdiv => U256.sdiv
  | .mod => (· % ·)
  | .smod => U256.smod
  | .shl => fun x y => y <<< x.toNat
  | .shr => fun x y => y >>> x.toNat
  | .sar => fun x y => U256.arithmeticShiftRight y x.toNat

def Bin.code : Bin → Nat
  | .eq => 0 | .lt => 1 | .gt => 2 | .slt => 3 | .sgt => 4 | .and => 5 | .or => 6 | .xor => 7
  | .signextend => 8 | .byte => 9 | .add => 10 | .sub => 11 | .mul => 12 | .div => 13 | .sdiv => 14
  | .mod => 15 | .smod => 16 | .shl => 17 | .shr => 18 | .sar => 19

theorem Bin.code_inj {o p : Bin} (same : o.code = p.code) : o = p := by
  cases o <;> cases p <;> first | rfl | cases same

/-- A word or a byte string. The first group are words, the second group (from `nil` on) strings,
each piece in front of the rest `t`. -/
inductive Exp
  /-- A constant. -/
  | lit (n : Nat)
  | var (i : Nat)
  /-- A word and a constant. -/
  | plus (x : Exp) (k : Nat)
  | iszero (x : Exp)
  | not (x : Exp)
  | clz (x : Exp)
  | bin (o : Bin) (x y : Exp)
  /-- The word the memory held at `x + k` when the block began. -/
  | word (x : Exp) (k : Nat)
  /-- The word whose bytes are a string. -/
  | join (s : Exp)
  | keccak (s : Exp)
  | calldata (x : Exp)
  | calldatasize
  | callvalue
  | address
  | returndatasize
  | nil
  /-- `n` bytes of the word `x`, from byte `i`. -/
  | seg (x : Exp) (i n : Nat) (t : Exp)
  /-- `n` bytes the memory held at `x + k` when the block began. -/
  | mem (x : Exp) (k n : Nat) (t : Exp)
  /-- `n` bytes of the call data from `x + k`, zeros past the end. -/
  | data (x : Exp) (k n : Nat) (t : Exp)

/-- What the variables stand for, the memory at the start of the block, and the frame. -/
structure Env where
  vars : List U256
  tail : List U256
  memory : Memory
  returnData : Bytes
  ctx : CallContext
  limit : Nat

def Exp.isNil : Exp → Bool
  | .nil => true
  | _ => false

/-- `n` bytes of a word from byte `i`; the whole word is written as such. -/
def piece (x : U256) (i n : Nat) : Bytes :=
  bif Nat.beq i 0 && Nat.beq n 32 then x.toBytes else (x.toBytes.drop i).take n

/-- `a ++ b`, without the empty string at the end. -/
def glue (a b : Bytes) (last : Bool) : Bytes := bif last then a else a ++ b

theorem piece_eq (x : U256) (i n : Nat) : piece x i n = (x.toBytes.drop i).take n := by
  rw [piece]
  cases whole : Nat.beq i 0 && Nat.beq n 32 with
  | false => rfl
  | true =>
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at whole
    obtain ⟨rfl, rfl⟩ := whole
    rw [Bool.cond_true, List.drop_zero, List.take_of_length_le (Nat.le_refl 32)]

mutual
/-- The word an expression stands for. -/
def Exp.den (ρ : Env) : Exp → U256
  | .lit n => n.toU256
  | .var i => ρ.vars.getD i 0
  | .plus x k => x.den ρ + k.toU256
  | .iszero x => U256.eqCheck (x.den ρ) 0
  | .not x => ~~~ x.den ρ
  | .clz x => (U256.leadingZeros (x.den ρ)).toU256
  | .bin o x y => o.den (x.den ρ) (y.den ρ)
  | .word x k => ρ.memory.wordAt ((x.den ρ).toNat + k)
  | .join s => Bytes.toU256 (s.str ρ)
  | .keccak s => (s.str ρ).keccak
  | .calldata x => Bytes.toU256 (ρ.ctx.calldata.sliceD (x.den ρ).toNat 32 0)
  | .calldatasize => ρ.ctx.calldata.length.toU256
  | .callvalue => ρ.ctx.value
  | .address => ρ.ctx.recipient.toU256
  | .returndatasize => ρ.returnData.length.toU256
  | _ => 0
/-- The string an expression stands for. -/
def Exp.str (ρ : Env) : Exp → Bytes
  | .seg x i n t => glue (piece (x.den ρ) i n) (t.str ρ) t.isNil
  | .mem x k n t => glue (ρ.memory.read ((x.den ρ).toNat + k) n).1 (t.str ρ) t.isNil
  | .data x k n t => glue (ρ.ctx.calldata.sliceD ((x.den ρ).toNat + k) n 0) (t.str ρ) t.isNil
  | _ => []
end

theorem Exp.str_nil (ρ : Env) : Exp.nil.str ρ = [] := by rw [Exp.str] <;> intros <;> contradiction

private theorem glue_eq (ρ : Env) (a : Bytes) (t : Exp) :
    glue a (t.str ρ) t.isNil = a ++ t.str ρ := by
  cases t <;> first | rfl | rw [Exp.isNil, Exp.str_nil, List.append_nil]; rfl

theorem Exp.str_seg (ρ : Env) (x : Exp) (i n : Nat) (t : Exp) :
    (Exp.seg x i n t).str ρ = ((x.den ρ).toBytes.drop i).take n ++ t.str ρ := by
  rw [Exp.str, glue_eq, piece_eq]

theorem Exp.str_mem (ρ : Env) (x : Exp) (k n : Nat) (t : Exp) :
    (Exp.mem x k n t).str ρ = (ρ.memory.read ((x.den ρ).toNat + k) n).1 ++ t.str ρ := by
  rw [Exp.str, glue_eq]

theorem Exp.str_data (ρ : Env) (x : Exp) (k n : Nat) (t : Exp) :
    (Exp.data x k n t).str ρ = ρ.ctx.calldata.sliceD ((x.den ρ).toNat + k) n 0 ++ t.str ρ := by
  rw [Exp.str, glue_eq]

def Exp.beq : Exp → Exp → Bool
  | .lit n, .lit m => Nat.beq n m
  | .var i, .var j => Nat.beq i j
  | .plus x k, .plus y l => Nat.beq k l && x.beq y
  | .iszero x, .iszero y => x.beq y
  | .not x, .not y => x.beq y
  | .clz x, .clz y => x.beq y
  | .bin o x y, .bin p x' y' => Nat.beq o.code p.code && (x.beq x' && y.beq y')
  | .word x k, .word y l => Nat.beq k l && x.beq y
  | .join x, .join y => x.beq y
  | .keccak x, .keccak y => x.beq y
  | .calldata x, .calldata y => x.beq y
  | .calldatasize, .calldatasize => true
  | .callvalue, .callvalue => true
  | .address, .address => true
  | .returndatasize, .returndatasize => true
  | .nil, .nil => true
  | .seg x i n t, .seg y j m u => Nat.beq i j && (Nat.beq n m && (x.beq y && t.beq u))
  | .mem x i n t, .mem y j m u => Nat.beq i j && (Nat.beq n m && (x.beq y && t.beq u))
  | .data x i n t, .data y j m u => Nat.beq i j && (Nat.beq n m && (x.beq y && t.beq u))
  | _, _ => false

theorem Exp.eq_of_beq {x y : Exp} (same : x.beq y = true) : x = y := by
  induction x generalizing y with
  | calldatasize | callvalue | address | returndatasize | nil =>
    cases y <;> first | rfl | cases same
  | _ =>
    cases y <;> simp only [Exp.beq, Bool.and_eq_true, Nat.beq_eq, Bool.false_eq_true] at same
    simp only [Exp.lit.injEq, Exp.var.injEq, Exp.plus.injEq, Exp.iszero.injEq, Exp.not.injEq,
      Exp.clz.injEq, Exp.bin.injEq, Exp.word.injEq, Exp.join.injEq, Exp.keccak.injEq,
      Exp.calldata.injEq, Exp.seg.injEq, Exp.mem.injEq, Exp.data.injEq]
    grind [Bin.code_inj]

/-- One past the largest word. -/
scoped notation "wordSize" => 0x10000000000000000000000000000000000000000000000000000000000000000

private theorem toU256_mod (n : Nat) : (n % wordSize).toU256 = n.toU256 := by
  apply U256.toNat_inj
  rw [U256.toNat_toU256, U256.toNat_toU256, Nat.lowBits_eq, Nat.lowBits_eq]
  exact Nat.mod_mod _ _

private theorem add_zero_word (x : U256) : x + (0 : Nat).toU256 = x := by
  apply U256.toNat_inj
  rw [U256.toNat_add, U256.toNat_toU256, Nat.lowBits_eq, Nat.lowBits_eq]
  have := U256.toNat_lt x
  omega

private theorem add_add_word (x : U256) (a b : Nat) :
    x + a.toU256 + b.toU256 = x + (a + b).toU256 := by
  apply U256.toNat_inj
  simp only [U256.toNat_add, U256.toNat_toU256, Nat.lowBits_eq]
  omega

private theorem add_comm_word (x y : U256) : x + y = y + x := by
  apply U256.toNat_inj
  rw [U256.toNat_add, U256.toNat_add, Nat.add_comm]

private theorem add_right_comm_word (x y z : U256) : x + y + z = x + z + y := by
  apply U256.toNat_inj
  simp only [U256.toNat_add, Nat.lowBits_eq]
  omega

/-- A word plus a constant. -/
def Exp.plusN (x : Exp) (k : Nat) : Exp :=
  match x with
  | .lit n => .lit ((n + k) % wordSize)
  | .plus b l => bif Nat.beq ((l + k) % wordSize) 0 then b else .plus b ((l + k) % wordSize)
  | x => bif Nat.beq k 0 then x else .plus x k

theorem Exp.den_plusN (ρ : Env) (x : Exp) (k : Nat) :
    (x.plusN k).den ρ = x.den ρ + k.toU256 := by
  have other : (bif Nat.beq k 0 then x else .plus x k).den ρ = x.den ρ + k.toU256 := by
    cases zero : Nat.beq k 0 with
    | false => rfl
    | true => rw [Nat.beq_eq] at zero; rw [zero, add_zero_word]; rfl
  cases x with
  | lit n =>
    simp only [Exp.plusN, Exp.den]
    rw [toU256_mod, Nat.toU256_add_toU256]
  | plus b l =>
    simp only [Exp.plusN, Exp.den]
    cases zero : Nat.beq ((l + k) % wordSize) 0 with
    | false => rw [Bool.cond_false, Exp.den, toU256_mod, add_add_word]
    | true =>
      rw [Nat.beq_eq] at zero
      rw [Bool.cond_true, add_add_word, ← toU256_mod, zero, add_zero_word]
  | _ => exact other

/-- An address as a base and a constant; the base of a constant is the word 0. -/
def Exp.base : Exp → Exp
  | .lit _ => .lit 0
  | .plus b _ => b
  | x => x
def Exp.off : Exp → Nat
  | .lit n => n
  | .plus _ k => k
  | _ => 0

theorem Exp.den_base (ρ : Env) (x : Exp) : x.den ρ = x.base.den ρ + x.off.toU256 := by
  cases x with
  | lit n => rw [Exp.base, Exp.off, Exp.den, Exp.den, Nat.toU256_add_toU256, Nat.zero_add]
  | plus => rfl
  | _ => exact (add_zero_word _).symm

def Exp.add (x y : Exp) : Exp :=
  match x, y with
  | .lit n, y => y.plusN n
  | x, .lit n => x.plusN n
  | .plus a k, .plus b l => .plusN (.plusN (.bin .add a b) l) k
  | .plus a k, y => .plusN (.bin .add a y) k
  | x, .plus b l => .plusN (.bin .add x b) l
  | x, y => .bin .add x y

theorem Exp.den_add (ρ : Env) (x y : Exp) : (x.add y).den ρ = x.den ρ + y.den ρ := by
  unfold Exp.add
  split
  · rw [Exp.den_plusN, add_comm_word]; rfl
  · rw [Exp.den_plusN]; rfl
  · rw [Exp.den_plusN, Exp.den_plusN]
    simp only [Exp.den, Bin.den]
    rw [add_right_comm_word (Exp.den ρ _), add_comm_word _ (_ + _), add_comm_word (Exp.den ρ _ + _),
      ← add_comm_word (_ + _)]
    apply U256.toNat_inj
    simp only [U256.toNat_add, Nat.lowBits_eq]
    omega
  · rw [Exp.den_plusN]; exact add_right_comm_word _ _ _
  · rw [Exp.den_plusN]
    apply U256.toNat_inj
    simp only [Exp.den, Bin.den, U256.toNat_add, Nat.lowBits_eq]
    omega
  · rfl

def Exp.sub (x y : Exp) : Exp :=
  bif x.base.beq y.base then .lit ((x.off + (wordSize - y.off % wordSize)) % wordSize)
  else match y with
    | .lit n => x.plusN (wordSize - n % wordSize)
    | y => .bin .sub x y

theorem Exp.den_sub (ρ : Env) (x y : Exp) : (x.sub y).den ρ = x.den ρ - y.den ρ := by
  unfold Exp.sub
  cases same : x.base.beq y.base with
  | true =>
    rw [Bool.cond_true, Exp.den_base ρ x, Exp.den_base ρ y, Exp.eq_of_beq same]
    apply U256.toNat_inj
    have := U256.toNat_lt (y.base.den ρ)
    simp only [Exp.den, U256.toNat_add, U256.toNat_sub, U256.toNat_toU256, Nat.lowBits_eq]
    omega
  | false =>
    rw [Bool.cond_false]
    split
    · rw [Exp.den_plusN]
      apply U256.toNat_inj
      have := U256.toNat_lt (x.den ρ)
      simp only [Exp.den, U256.toNat_add, U256.toNat_sub, U256.toNat_toU256, Nat.lowBits_eq]
      omega
    · rfl

/-- An operation on two constants, for the operations solc leaves in the code. -/
def Bin.fold (o : Bin) (m n : Nat) : Option Nat :=
  match o with
  | .and => some (Nat.land (m % wordSize) (n % wordSize))
  | .or => some (Nat.lor (m % wordSize) (n % wordSize))
  | .xor => some (Nat.xor (m % wordSize) (n % wordSize))
  | .shl => bif Nat.ble 256 m then none else some (Nat.shiftLeft (n % wordSize) m % wordSize)
  | .shr => bif Nat.ble 256 m then bif Nat.blt m wordSize then some 0 else none
    else some (Nat.shiftRight (n % wordSize) m)
  | .div => bif Nat.beq (n % wordSize) 0 then none else some (m % wordSize / (n % wordSize))
  | .mod => bif Nat.beq (n % wordSize) 0 then none else some (m % wordSize % (n % wordSize))
  | .mul => some (m * n % wordSize)
  | .eq => some (bif Nat.beq (m % wordSize) (n % wordSize) then 1 else 0)
  | .lt => some (bif Nat.blt (m % wordSize) (n % wordSize) then 1 else 0)
  | .gt => some (bif Nat.blt (n % wordSize) (m % wordSize) then 1 else 0)
  | _ => none

private theorem toNat_toU256' (n : Nat) : (Nat.toU256 n).toNat = n % wordSize := by
  rw [U256.toNat_toU256, Nat.lowBits_eq]; rfl

theorem Bin.den_fold {o : Bin} {m n k : Nat} (h : o.fold m n = some k) :
    k.toU256 = o.den m.toU256 n.toU256 := by
  have small : m < 256 → m % wordSize = m := fun h => Nat.mod_eq_of_lt (by omega)
  have flag : ∀ {p : Prop} [Decidable p] {b : Bool}, (b = true ↔ p) →
      Nat.toU256 (bif b then 1 else 0) = if p then (1 : U256) else 0 := by
    intro p _ b same
    cases b with
    | true => rw [ite_eq_left (same.mp rfl)]; rfl
    | false => rw [ite_eq_right (fun h => Bool.false_ne_true (same.mpr h))]; rfl
  cases o <;> simp only [Bin.fold, Option.some.injEq, reduceCtorEq] at h
  case eq =>
    subst h
    refine flag ?_
    rw [Nat.beq_eq, ← toNat_toU256', ← toNat_toU256']
    exact ⟨U256.toNat_inj _ _, congrArg _⟩
  case lt =>
    subst h
    refine flag ?_
    rw [Nat.blt_eq, ← toNat_toU256', ← toNat_toU256']
    exact U256.lt_iff_toNat_lt_toNat.symm
  case gt =>
    subst h
    refine flag ?_
    rw [Nat.blt_eq, ← toNat_toU256', ← toNat_toU256']
    exact U256.lt_iff_toNat_lt_toNat.symm
  case and =>
    subst h
    apply U256.toNat_inj
    rw [Bin.den, U256.toNat_and, toNat_toU256', toNat_toU256', toNat_toU256']
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide)))
  case or =>
    subst h
    apply U256.toNat_inj
    rw [Bin.den, U256.toNat_or, toNat_toU256', toNat_toU256', toNat_toU256']
    exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow (n := 256) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)))
  case xor =>
    subst h
    apply U256.toNat_inj
    rw [Bin.den, U256.toNat_xor, toNat_toU256', toNat_toU256', toNat_toU256']
    exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 256) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)))
  case mul =>
    subst h
    rw [toU256_mod]
    exact (Nat.toU256_mul_toU256 m n).symm
  case shl =>
    cases big : Nat.ble 256 m with
    | true => rw [big] at h; cases h
    | false =>
      rw [big, Bool.cond_false, Option.some.injEq] at h
      subst h
      rw [toU256_mod]
      have lt : m < 256 := Nat.lt_of_not_le (fun h => by
        rw [Nat.ble_eq_true_of_le h] at big; cases big)
      apply U256.toNat_inj
      simp only [Bin.den]
      rw [U256.toNat_shiftLeft, toNat_toU256', toNat_toU256', toNat_toU256', small lt]
      rfl
  case shr =>
    cases big : Nat.ble 256 m with
    | true =>
      rw [big, Bool.cond_true] at h
      cases fits : Nat.blt m wordSize with
      | false => rw [fits] at h; cases h
      | true =>
        rw [fits, Bool.cond_true, Option.some.injEq] at h
        subst h
        apply U256.toNat_inj
        simp only [Bin.den]
        rw [U256.toNat_shiftRight, toNat_toU256', toNat_toU256', toNat_toU256',
          Nat.mod_eq_of_lt (Nat.blt_eq.mp fits), Nat.shiftRight_eq_div_pow]
        have lt : n % wordSize < 2 ^ 256 := Nat.mod_lt _ (by decide)
        exact (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le lt
          (Nat.pow_le_pow_right (by decide) (Nat.ble_eq.mp big)))).symm
    | false =>
      rw [big, Bool.cond_false, Option.some.injEq] at h
      subst h
      have lt : m < 256 := Nat.lt_of_not_le (fun h => by
        rw [Nat.ble_eq_true_of_le h] at big; cases big)
      apply U256.toNat_inj
      simp only [Bin.den]
      rw [U256.toNat_shiftRight, toNat_toU256', toNat_toU256', toNat_toU256', small lt]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.mod_lt _ (by decide)))
  case div =>
    cases zero : Nat.beq (n % wordSize) 0 with
    | true => rw [zero] at h; cases h
    | false =>
      rw [zero, Bool.cond_false, Option.some.injEq] at h
      subst h
      have some_ : n.toU256 ≠ 0 := fun h => by
        have := congrArg U256.toNat h
        rw [toNat_toU256'] at this
        exact Nat.ne_of_beq_eq_false zero this
      apply U256.toNat_inj
      simp only [Bin.den]
      rw [U256.toNat_div some_, toNat_toU256', toNat_toU256', toNat_toU256']
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide)))
  case mod =>
    cases zero : Nat.beq (n % wordSize) 0 with
    | true => rw [zero] at h; cases h
    | false =>
      rw [zero, Bool.cond_false, Option.some.injEq] at h
      subst h
      have some_ : n.toU256 ≠ 0 := fun h => by
        have := congrArg U256.toNat h
        rw [toNat_toU256'] at this
        exact Nat.ne_of_beq_eq_false zero this
      apply U256.toNat_inj
      simp only [Bin.den]
      rw [U256.toNat_mod some_, toNat_toU256', toNat_toU256', toNat_toU256']
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by decide)))

/-- The operation, simplified. -/
def Exp.op (o : Bin) (x y : Exp) : Exp :=
  match o with
  | .add => x.add y
  | .sub => x.sub y
  | o => match x, y with
    | .lit m, .lit n => match o.fold m n with
      | some k => .lit k
      | none => .bin o x y
    | _, _ => .bin o x y

theorem Exp.den_op (ρ : Env) (o : Bin) (x y : Exp) :
    (Exp.op o x y).den ρ = o.den (x.den ρ) (y.den ρ) := by
  unfold Exp.op
  split
  · exact Exp.den_add ρ x y
  · exact Exp.den_sub ρ x y
  · split
    · split
      · rename_i folds
        exact Bin.den_fold folds
      · rfl
    · rfl

def Exp.isz (x : Exp) : Exp :=
  match x with
  | .lit n => .lit (bif Nat.beq (n % wordSize) 0 then 1 else 0)
  | x => .iszero x

theorem Exp.den_isz (ρ : Env) (x : Exp) : x.isz.den ρ = U256.eqCheck (x.den ρ) 0 := by
  unfold Exp.isz
  split
  · exact Bin.den_fold (o := .eq) (n := 0) rfl
  · rfl

def Exp.inv (x : Exp) : Exp :=
  match x with
  | .lit n => .lit (wordSize - 1 - n % wordSize)
  | x => .not x

theorem Exp.den_inv (ρ : Env) (x : Exp) : x.inv.den ρ = ~~~ x.den ρ := by
  unfold Exp.inv
  split
  · apply U256.toNat_inj
    rw [Exp.den, Exp.den, U256.toNat_complement, toNat_toU256', toNat_toU256']
    omega
  · rfl

end Blanc.Lift.Sym
