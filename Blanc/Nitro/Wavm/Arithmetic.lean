import Blanc.Nitro.Wavm.Commitment
import Blanc.Nitro.Wavm.Machine

/-!
# What the integer, conversion and memory operations of WAVM compute

The meaning of these operations is that of the WebAssembly specification.
-/

namespace Blanc.Nitro

open Jaune

/--
Whether a comparison holds of `a` and `b`.
-/
def Comparison.holds {n : Nat} (a b : BitVec n) : Comparison → Bool
  -- Equality is the same for signed and unsigned numbers.
  | .eq => a == b
  | .ne => a != b
  -- `slt` and `sle` compare signed numbers, and `ult` and `ule` unsigned ones.
  | .lt_s => a.slt b
  | .lt_u => a.ult b
  | .gt_s => b.slt a
  | .gt_u => b.ult a
  | .le_s => a.sle b
  | .le_u => a.ule b
  | .ge_s => b.sle a
  | .ge_u => b.ule a

/--
The result of a bit count on `a`.
-/
def BitCount.apply {n : Nat} (a : BitVec n) : BitCount → BitVec n
  -- The number of zero bits above the highest one bit, or `n` if there is none.
  | .clz => a.clz
  -- The number of zero bits below the lowest one bit, or `n` if there is none.
  | .ctz => a.ctz
  -- The number of one bits.
  | .popcnt => a.cpop

/--
The result of an operation on `a` and `b`, or nothing where the operation fails.
-/
def Arithmetic.apply {n : Nat} (a b : BitVec n) : Arithmetic → Option (BitVec n)
  -- Sums, differences and products drop the bits that do not fit.
  | .add => some (a + b)
  | .sub => some (a - b)
  | .mul => some (a * b)
  -- Division rounds towards zero. It fails for a zero divisor, and where the quotient of two
  -- signed numbers does not fit, which is so only for the smallest number divided by `-1`.
  | .div_s => if b = 0 ∨ (a = BitVec.intMin n ∧ b = -1) then none else some (a.sdiv b)
  | .div_u => if b = 0 then none else some (a / b)
  -- The remainder is what that division leaves, so a signed one has the sign of `a`.
  | .rem_s => if b = 0 then none else some (a.srem b)
  | .rem_u => if b = 0 then none else some (a % b)
  -- These work on each bit.
  | .and => some (a &&& b)
  | .or => some (a ||| b)
  | .xor => some (a ^^^ b)
  -- Shifts and rotations use the remainder of `b` by the number of bits. `sshiftRight` fills up
  -- with the sign of `a`.
  | .shl => some (a <<< (b.toNat % n))
  | .shr_s => some (a.sshiftRight (b.toNat % n))
  | .shr_u => some (a >>> (b.toNat % n))
  | .rotl => some (a.rotateLeft b.toNat)
  | .rotr => some (a.rotateRight b.toNat)

/--
The result of a conversion, or nothing where the value is not of the type that it converts.
-/
def Conversion.apply : Conversion → Value → Option Value
  -- Keep the low 32 bits.
  | .i32_wrap_i64, .i64 x => some (.i32 (x.setWidth 32))
  -- Widen a number, a signed one with its sign and an unsigned one with zeros.
  | .i64_extend_i32_s, .i32 x => some (.i64 (x.signExtend 64))
  | .i64_extend_i32_u, .i32 x => some (.i64 (x.setWidth 64))
  -- Read the same bits as a value of the other kind.
  | .i32_reinterpret_f32, .f32 bits => some (.i32 bits)
  | .i64_reinterpret_f64, .f64 bits => some (.i64 bits)
  | .f32_reinterpret_i32, .i32 x => some (.f32 x)
  | .f64_reinterpret_i64, .i64 x => some (.f64 x)
  -- Take the low 8, 16 or 32 bits for a signed number and widen it with its sign.
  | .i32_extend8_s, .i32 x => some (.i32 ((x.setWidth 8).signExtend 32))
  | .i32_extend16_s, .i32 x => some (.i32 ((x.setWidth 16).signExtend 32))
  | .i64_extend8_s, .i64 x => some (.i64 ((x.setWidth 8).signExtend 64))
  | .i64_extend16_s, .i64 x => some (.i64 ((x.setWidth 16).signExtend 64))
  | .i64_extend32_s, .i64 x => some (.i64 ((x.setWidth 32).signExtend 64))
  -- No other value can be converted so.
  | _, _ => none

/--
How many bytes a read takes from memory.
-/
def Load.size : Load → Nat
  | .i32_load8_s | .i32_load8_u | .i64_load8_s | .i64_load8_u => 1
  | .i32_load16_s | .i32_load16_u | .i64_load16_s | .i64_load16_u => 2
  | .i32_load | .f32_load | .i64_load32_s | .i64_load32_u => 4
  | .i64_load | .f64_load => 8

/--
The value that a read gives, where `x` is the number that the bytes write.
-/
def Load.value (x : Nat) : Load → Value
  -- These reads take all the bits of the value.
  | .i32_load => .i32 (.ofNat 32 x)
  | .i64_load => .i64 (.ofNat 64 x)
  | .f32_load => .f32 (.ofNat 32 x)
  | .f64_load => .f64 (.ofNat 64 x)
  -- These take fewer bits. A signed number is widened with its sign, an unsigned one with zeros.
  | .i32_load8_s => .i32 ((BitVec.ofNat 8 x).signExtend 32)
  | .i32_load8_u => .i32 (.ofNat 32 x)
  | .i32_load16_s => .i32 ((BitVec.ofNat 16 x).signExtend 32)
  | .i32_load16_u => .i32 (.ofNat 32 x)
  | .i64_load8_s => .i64 ((BitVec.ofNat 8 x).signExtend 64)
  | .i64_load8_u => .i64 (.ofNat 64 x)
  | .i64_load16_s => .i64 ((BitVec.ofNat 16 x).signExtend 64)
  | .i64_load16_u => .i64 (.ofNat 64 x)
  | .i64_load32_s => .i64 ((BitVec.ofNat 32 x).signExtend 64)
  | .i64_load32_u => .i64 (.ofNat 64 x)

/--
`value` as `size` bytes, the least significant first. Higher digits that do not fit are dropped.
-/
def littleEndian (size value : Nat) : Bytes := (bigEndian size value).reverse

/--
The type of the value that is written to memory.
-/
def Store.type : Store → ValueType
  | .i32_store | .i32_store8 | .i32_store16 => .i32
  | .i64_store | .i64_store8 | .i64_store16 | .i64_store32 => .i64
  | .f32_store => .f32
  | .f64_store => .f64

/--
The bytes that a write puts into memory, or nothing where the value is not of the type written.
-/
def Store.bytes : Store → Value → Option Bytes
  -- These writes take all the bits of the value.
  | .i32_store, .i32 x => some (littleEndian 4 x.toNat)
  | .i64_store, .i64 x => some (littleEndian 8 x.toNat)
  | .f32_store, .f32 bits => some (littleEndian 4 bits.toNat)
  | .f64_store, .f64 bits => some (littleEndian 8 bits.toNat)
  -- These take the low bits only.
  | .i32_store8, .i32 x => some (littleEndian 1 x.toNat)
  | .i32_store16, .i32 x => some (littleEndian 2 x.toNat)
  | .i64_store8, .i64 x => some (littleEndian 1 x.toNat)
  | .i64_store16, .i64 x => some (littleEndian 2 x.toNat)
  | .i64_store32, .i64 x => some (littleEndian 4 x.toNat)
  -- No other value can be written so.
  | _, _ => none

/--
The `size` bytes of a memory from `address` on, or nothing if they go past its end.
-/
def Memory.read (memory : Memory) (address size : Nat) : Option Bytes :=
  if address + size ≤ memory.content.length then
    some (memory.content.extract address (address + size))
  else none

/--
The memory with `bytes` written from `address` on, or nothing if they go past its end.
-/
def Memory.write (memory : Memory) (address : Nat) (bytes : Bytes) : Option Memory :=
  -- Where the written bytes end.
  let after := address + bytes.length
  if after ≤ memory.content.length then
    some { memory with content :=
      memory.content.take address ++ bytes ++ memory.content.drop after }
  else none

/--
The 32 bytes of a memory from `address` on, or nothing if `address` is not a multiple of 32 or
they go past the end.
-/
def Memory.readWord (memory : Memory) (address : Nat) : Option Bytes :=
  if address % 32 = 0 then memory.read address 32 else none

/--
The bytes in one page of memory.
-/
def pageSize : Nat := 65536

/--
The number of pages that a memory has.
-/
def Memory.pages (memory : Memory) : Nat := memory.content.length / pageSize

end Blanc.Nitro
