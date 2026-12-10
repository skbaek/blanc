import Jaune.Basic

/-!
# Byte windows over an appended list (contract-neutral)

A window `(A ++ B).sliceD m n d` that lies inside `A` reads `A` alone. The position manager's
`multicall` walk (`GasMulticall.bytes_window_left`) and the withdrawal request's readers
(`Blanc.V4.sliceD_append_left`) both use it; this is its one home.
-/

namespace Blanc.Lift

open Jaune

/-- A window inside the first of two lists reads the first alone. -/
theorem bytes_window_left {A B : Bytes} {m n : Nat} (h : m + n ≤ A.length) (d : UInt8) :
    (A ++ B).sliceD m n d = A.sliceD m n d := by
  unfold List.sliceD
  rw [List.drop_append_of_le_length (by omega),
    List.takeD_eq_take d (by rw [List.length_append, List.length_drop]; omega),
    List.takeD_eq_take d (by rw [List.length_drop]; omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

end Blanc.Lift
