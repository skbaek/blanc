import Blanc.Lift.MemFacts

/-! # Reading the first full word of a return-data copy -/

namespace Blanc.Lift

open Jaune

/-- A read at a write's start, no longer than the write, returns the written prefix. -/
theorem Memory.read_write_take (m : Memory) (i n : Nat) (bs : Bytes) (hn : n ≤ bs.length) :
    ((m.write i bs).read i n).1 = bs.take n := by
  have exactRead := Memory.read_write_exact m i bs
  rw [show bs.length = n + (bs.length - n) by omega, Memory.read_append] at exactRead
  have prefixRead := congrArg (List.take n) exactRead
  rwa [List.take_left' (Memory.read_length _ _ _)] at prefixRead

/-- A copy of at least one word from within the reply leaves the first
32 source bytes at its destination, even when the copy is longer. -/
theorem Memory.wordAt_write_sliceD (m : Memory) (i : Nat) (out : Bytes) (o n : Nat)
    (size : 32 ≤ n) (within : o + n ≤ out.length) :
    (m.write i (out.sliceD o n 0)).wordAt i = Bytes.toU256 ((out.drop o).take 32) := by
  unfold Jaune.Memory.wordAt List.sliceD
  rw [Memory.read_write_take _ _ _ _ (by rw [List.takeD_length]; exact size)]
  rw [List.takeD_eq_take 0 (by rw [List.length_drop]; omega), List.take_take, Nat.min_eq_left size]

end Blanc.Lift
