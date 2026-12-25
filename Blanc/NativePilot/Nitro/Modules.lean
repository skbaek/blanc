import Blanc.NativePilot.Nitro.Host

/-!
# Updating the authenticated module tree
-/

set_option compiler.extract_closed false

namespace Blanc.NativePilot.Nitro
open Blanc.NativePilot.Compiler Blanc.NativePilot.Compiler.Op Blanc.NativePilot.Blocks

/- The scratch words here hold the appended module commitment, last
   index, original path, and length. The next path starts immediately
   after the original. In the balanced case there is no next path. -/
private abbrev newModule := scratch
private abbrev lastIdx := scratch + 32
private abbrev lastPath := scratch + 64
private abbrev treeSize := temp

def moduleBlocks : List Block := grouped[
  -- [pointer, wide opcode] and [_, wide opcode]. The opcode stays on the
  -- stack.
  b "link" [.enter "leaf.check" "leaf.aligned",
    ops[p cursor, mload, calldataload, p newModule, mstore, p cursor, mstore],
    .go "last"],
  b "last" ([
    ops[p cursor, mload, p 180, add, dup 0, calldataload, p 224, shr,
        dup 0, p lastIdx, mstore, swap 0, p 4, add, dup 0, p lastPath, mstore],
    .enter "fold" "module.prove",
    ops[p modules, mload, xor], .jnz "WRONG_ROOT_FOR_LEAF",
    ops[p cursor, mstore, p lastIdx, mload, dup 0, p 1, add, dup 0, p treeSize, mstore, Op.and],
    .jnz "unbalanced"] ++
    check [p 1, p lastPath, mload, calldataload, p 0, byte, shl, p treeSize, mload, xor]
      "WRONG_LEAF" ++ [
    ops[dup 0, p 0x24, eq], .jnz "remove.module",
    ops[p 0, p newModule, mload, p treeSize, mload], .go "grow.tree"]),
  b "unbalanced" [
    ops[p 0, p treeSize, mload, p cursor, mload], .enter "fold" "fold.module",
    ops[p modules, mload, xor], .jnz "WRONG_ROOT_FOR_ZERO",
    ops[dup 1, p 0x24, eq], .jnz "remove.module",
    ops[p newModule, mload, p treeSize, mload, p cursor, mload], .enter "fold" "fold.module",
    .go "added"],
  b "grow.tree" [
    -- [n,h,z]. The last module proof left its prefix in scratch.
    ops[dup 0, p 1, eq], .jnz "join.tree",
    ops[dup 2, p 77, mstore, swap 0, p 45, mstore, p 83, p 26, keccak256,
        dup 2, p 45, mstore, p 83, p 26, keccak256, swap 2, pop, swap 0, p 1, shr],
    .go "grow.tree"],
  gotoBlock "join.tree" [
    pop, p 77, mstore, p modules, mload, p 45, mstore, p 83, p 26, keccak256] "added",
  gotoBlock "added" [p modules, mstore, p treeSize, mload] "push.i32",
  -- Removing the first leaf of the right half restores the left half.
  -- This holds for a power of two, where x XOR (x - 1) exceeds x - 1. It
  -- does not for zero, because x - 1 wraps to the greatest word.
  b "remove.module" [
    ops[p lastIdx, mload, p 1, dup 1, sub, dup 0, swap 1, xor, Op.gt], .jnz "shrink",
    .go "remove.zero"],
  b "remove.zero" [
    ops[p 0, p lastIdx, mload, p lastPath, mload],
    .tail "fold" "fold.module" "set.modules"],
  gotoBlock "shrink" [p 32, p cursor, mload, sub, calldataload] "set.modules"]

end Blanc.NativePilot.Nitro
