import Blanc.Lift.SpinePred

/-! # Recovering a spine predecessor from a certified instruction table -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- At an instruction start: if its successor position is in the table `tbl`, the start is the
tabled one. -/
def tablePredecessorAt (tbl : List (Nat × Nat)) (p : Nat) (b : UInt8) : Bool :=
  ((tbl.lookup (p + 1 + pushWidth b)).map (· == p)).getD true

/-- Recover the instruction executed immediately before a tabled non-jump destination. -/
theorem spine_predecessor_of_table {C : ByteArray} (closed : StartClosed C)
    {tbl : List (Nat × Nat)}
    (checked : startsAllAt (tablePredecessorAt tbl) 0 (starts C.data.toList 0) C.data.toList = true)
    {F x : Frame.Run.Node} (hcode : F.start.context.code = C) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) {q p : Nat} (hq : x.start.pc = q) (hne : q ≠ 0)
    (lookup : tbl.lookup q = some p) (noJump : jumpable C q = false) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = p ∧
      y.start.context.code = C := by
  obtain ⟨y, hy, hyx⟩ := spine_pred_node hx (fun heq => hne (by rw [← hq, heq, hpc]))
  obtain ⟨hyc, hys⟩ := frame_spine_startAt closed hcode hpc y hy
  obtain ⟨b, hnext, hok⟩ := parentNext_startsAllAt closed checked hyx hyc hys (by rw [hq]; exact noJump)
  unfold tablePredecessorAt at hok
  rw [← hnext, hq, lookup, Option.map_some, Option.getD_some, beq_iff_eq] at hok
  exact ⟨y, hy, hyx, hok.symm, hyc⟩

end Blanc.Lift
