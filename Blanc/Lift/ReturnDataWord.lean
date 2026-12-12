import Jaune.KeccakSpec
import Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead

/-! # Reading the first full word of a return-data copy -/

namespace Blanc.Lift

open Jaune

/-- A copy of at least one word from within the reply leaves the first
32 source bytes at its destination, even when the copy is longer. -/
theorem Memory.wordAt_write_sliceD (m : Memory) (i : Nat) (out : Bytes) (o n : Nat)
    (size : 32 ≤ n) (within : o + n ≤ out.length) :
    (m.write i (out.sliceD o n 0)).wordAt i = Bytes.toU256 ((out.drop o).take 32) := by
  unfold Jaune.Memory.wordAt List.sliceD
  rw [Memory.read_write_take _ _ _ _ (by rw [List.takeD_length]; exact size)]
  congr 1
  refine List.ext_getElem ?_ ?_
  · simp only [List.length_take, List.takeD_length, List.length_drop]
    omega
  intro j hj _
  rw [List.getElem_take, Jaune.Keccak.FIPS.takeD_getElem', List.getElem_take,
    List.getD_eq_getElem _ _ (by rw [List.length_drop]; rw [List.length_take] at hj; omega)]

end Blanc.Lift
