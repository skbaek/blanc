import Blanc.NativePilot.Nitro.State

/-!
# WAVM integer, sign-extension and reinterpretation instructions
-/

set_option compiler.extract_closed false

namespace Blanc.NativePilot.Nitro
open Blanc.NativePilot.Compiler Blanc.NativePilot.Compiler.Op Blanc.NativePilot.Blocks

/- An operator number is the offset of an opcode in its 32-bit or 64-bit
   row. Adding 19 to a comparison makes every signed operator even
   and leaves the two kinds of row disjoint. The width is 0 or 1, for I32
   or I64. The other even operators do not depend on how their operands
   extend. A rotation starts from the original operand. -/
private def rows : List Block := grouped[
  -- [offset in the comparison rows] and [offset in the numeric rows]
  b "rel" [
    ops[p 11, p 11, dup 2, mod, p 19, add, swap 1, Op.div,
        dup 1, p 19, eq], .jnz "eqz", .go "numbers"],
  gotoBlock "num" [p 18, p 18, dup 2, mod, swap 1, Op.div] "numbers",
  -- A zero test reads the whole word, including any excess bits.
  b "eqz" [.invoke "pop", ops[dup 2, xor], .jnz "not.int", ops[iszero], .go "push.i32"],
  gotoBlock "pop.num" [dup 1] "pop.int",
  -- [width, operator]
  b "numbers" [
    .enter "pop.int" "pop.num", ops[dup 2, p 3, Op.gt], .jnz "unary",
    ops[swap 0], .enter "pop.int" "pop.num",
    -- [a, width, b, operator]. SIGNEXTEND leaves a word unchanged
    -- for a byte index above 30, as given by an odd operator.
    ops[dup 1, p 2, shl, p 3, Op.or, dup 4, p 1, Op.and, p 5, shl, Op.or,
        dup 3, dup 1, signextend, dup 2, dup 2, signextend,
        dup 6, p 18, Op.lt], .jnz "compare", .go "arithmetic"]]

/-- Equality, less than and greater than each give ten answers, in
    opcode order. Bit 20 is the answer of EQ for equal operands. -/
private def answers : Nat :=
  (0b1111000001 + 0b0011001110 <<< 10 + 0b1100110010 <<< 20) <<< 20

/-- Append a word to memory. -/
private def record : Line := [.plain .msize, mstore]

private def operators : List Block := grouped[
  -- [x, y, byte index, a, width, b, operator], with x and y extended
  gotoBlock "compare" [
    dup 1, dup 1, slt, dup 2, dup 2, sgt, dup 0, add, add, p 10, mul,
    dup 7, add, p answers, swap 0, shr, p 1, Op.and] "push.i32",
  -- Append the results of all fifteen operators 3..17 to memory, in
  -- order, and read the selected one. Only a division by zero or the
  -- overflowing signed division traps.
  b "arithmetic" [
    ops[p 6, dup 7, sub, p 4, Op.gt, dup 2, iszero, Op.and], .jnz "trap",
    ops[dup 1, dup 1, sdiv, dup 0, dup 4, signextend, dup 1, xor, dup 8, p 6, eq, mul],
    .jnz "trap",
    -- [quotient, x, y, byte index, a, width, b, operator]
    .ops ([add, sub, mul].flatMap (fun op => [dup 2, dup 2, op] ++ record) ++
      [dup 0] ++ record ++ record ++ [dup 1, dup 1, smod, dup 0] ++ record ++ record ++
      [Op.and, Op.or, xor].flatMap (fun op => [dup 1, dup 1, op] ++ record) ++
      -- [count, bits, x, y, byte index, a, width, b, operator]
      [p 32, dup 5, shl, p 1, dup 1, sub, dup 3, Op.and] ++
      [dup 2, dup 1, shl] ++ record ++ [dup 2, dup 1, sar, dup 0] ++ record ++ record ++
      -- Two adjacent copies of the operand contain both rotations.
      [dup 5, dup 0, dup 3, shl, Op.or, dup 0, dup 2, dup 4, sub, shr] ++ record ++
      [swap 0, shr] ++ record ++
      [dup 7, p 18, sub, p 5, shl, .plain .msize, sub, mload, dup 6]),
    .go "push.int"]]

private def unary : List Block := grouped[
  -- [x, width, operator]
  b "unary" [
    ops[dup 2, p 1, Op.and], .jnz "trailing", ops[dup 2], .jnz "popcount", .go "leading"],
  gotoBlock "leading" [.plain .clz, p 32, dup 2, shl, add, p 256, swap 0, sub] "count",
  -- A sentinel bit above the operand gives the count for zero.
  gotoBlock "trailing" [p 1, p 32, dup 3, shl, shl, Op.or, dup 0, p 0, sub, Op.and,
    .plain .clz, p 255, sub] "count",
  gotoBlock "popcount" [p 0, swap 0] "popcount.bit",
  b "popcount.bit" [
    ops[swap 0, dup 1, p 1, Op.and, add, swap 0, p 1, shr, dup 0], .jnz "popcount.bit",
    ops[pop], .go "count"],
  gotoBlock "count" [swap 0] "push.int"]

/-- Conversions between the widths, and casts that keep the width. -/
private def casts : List Block := grouped[
  -- [input width, opcode - 0x67]. The offset is odd only for the signed
  -- extension.
  b "resize" [.enter "pop.int" "pop.num",
    ops[dup 2, p 5, shl, p 32, Op.and, p 35, xor, signextend, swap 0, iszero], .go "push.int"],
  -- [opcode - 0xbc]. Four reinterpretations and five extensions
  b "cast" [ops[dup 0, p 8, Op.lt], .jnz "INVALID_OPCODE", .invoke "pop",
    ops[dup 2, p 4, Op.gt], .jnz "reinterpret", .go "extend.same"],
  -- [type, contents, output type]. The types differ in bit one.
  b "reinterpret" [
    ops[dup 2, xor, p 2, xor], .jnz "INVALID_REINTERPRET_TYPE", ops[swap 0], .go "push"],
  -- [type, contents, opcode - 0xbc]. The last three opcodes act on I64.
  b "extend.same" [
    ops[dup 2, p 5, Op.lt, xor], .jnz "BAD_EXTEND_SAME_TYPE_TYPE",
    ops[p 0x01000103, dup 2, p 23, add, byte, signextend, dup 1, p 5, Op.lt], .go "push.int"]]

def mathBlocks : List Block := grouped[
  b "math" [
    ops[p 0x45, dup 1, sub, dup 0, p 22, Op.gt], .jnz "rel",
    ops[p 0x67, dup 2, sub, dup 0, p 36, Op.gt], .jnz "num",
    -- 0xa7 narrows, 0xac and 0xad widen.
    ops[dup 0, p (0xa7-0x67), eq, p (0xac-0x67), dup 2, sub, p 2, Op.gt, dup 1, Op.or],
    .jnz "resize",
    ops[p (0xbc-0x67), dup 2, sub], .go "cast"]] ++
  rows ++ operators ++ unary ++ casts

end Blanc.NativePilot.Nitro
