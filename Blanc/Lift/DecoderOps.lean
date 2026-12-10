import Blanc.Lift.CheckFast

/-!
# Reading an operation through a decoder that agrees with `getOp`

`getOp_of_nextAtD` and `getOp_of_jumpAtD` are `getOp_of_nextAt` and `getOp_of_jumpAt`
(`Blanc/Lift/Sound.lean`) for `nextAtD dec` and `jumpAtD dec` (`Blanc/Lift/CheckFast.lean`), given
that `dec` agrees with `code.getOp` everywhere, as a trie decoder does by `getOpT_eq`. A walk that
checks its nodes by `decide +kernel` through the trie reads the operation back with these.
-/

namespace Blanc.Lift

open Jaune

theorem getOp_of_nextAtD {code : ByteArray} {dec : Nat → Option Op}
    (hdec : ∀ pc, dec pc = code.getOp pc) {pc : Nat} {n : NextOp}
    (h : nextAtD dec pc n = true) : code.getOp pc = some (.next n) := by
  rw [← hdec]
  unfold nextAtD at h
  split at h
  · rename_i n' hop; simp only [decide_eq_true_eq] at h; subst h; exact hop
  · cases h

theorem getOp_of_jumpAtD {code : ByteArray} {dec : Nat → Option Op}
    (hdec : ∀ pc, dec pc = code.getOp pc) {pc : Nat} {j : JumpOp}
    (h : jumpAtD dec pc j = true) : code.getOp pc = some (.jump j) := by
  rw [← hdec]
  unfold jumpAtD at h
  split at h
  · rename_i j' hop; simp only [decide_eq_true_eq] at h; subst h; exact hop
  · cases h

end Blanc.Lift
