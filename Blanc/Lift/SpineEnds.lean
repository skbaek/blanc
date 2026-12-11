import Blanc.Lift.SpineFinish
import Blanc.Chain.SegmentBridgeEnd

/-! # What a frame that finished must have passed

Contract-neutral. `Ends F Q nd` says: if `nd` lies on `F`'s spine and `F` finished (`STOP`,
`RETURN`: `Frame.rawFinished F.exit`), then `Q`. A finished frame's last node is a finishing halt
(`spine_last_finish`), and it lies on the spine of every node of `F`'s spine; so every step passes
`Ends` back, whatever its operation (stores and calls included, `Ends.cons`), and a node that is the
frame's last and does not finish it (a `REVERT`, a cut) satisfies it vacuously (`Ends.last`). A walk
in `Ends` proves `Q` only on the paths that go on: the branch where a check passed.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- If `nd` lies on `F`'s spine and `F` finished, then `Q`. -/
def Ends (F : Frame.Run.Node) (Q : Prop) (nd : Frame.Run.Node) (_ : Option Frame.Run.Node) : Prop :=
  Frame.Run.spine nd.run <:+ Frame.Run.spine F.run → Frame.rawFinished F.exit = true → Q

section

variable {F : Frame.Run.Node} {Q : Prop}

/-- A finished frame's finishing node lies on the spine of every node of its spine. -/
theorem finish_mem_of_suffix {nd : Frame.Run.Node}
    (loc : Frame.Run.spine nd.run <:+ Frame.Run.spine F.run) (fin : Frame.rawFinished F.exit = true) :
    ∃ n ∈ Frame.Run.spine nd.run, IsFinishNode n = true := by
  obtain ⟨n, hl, hf⟩ := spine_last_finish F.run fin
  obtain ⟨pre, eq⟩ := loc
  have ne : Frame.Run.spine nd.run ≠ [] := List.ne_nil_of_mem (spine_self_mem nd)
  rw [← eq, List.getLast?_append, List.getLast?_eq_some_getLast ne, Option.some_or] at hl
  exact ⟨n, (Option.some.inj hl) ▸ List.getLast_mem ne, hf⟩

/-- `Ends` passes back over any step. -/
theorem Ends.cons {nd nx : Frame.Run.Node} {e e' : Option Frame.Run.Node} (next : nd.parentNext = some nx)
    (k : Ends F Q nx e) : Ends F Q nd e' := fun loc fin => by
  rw [spine_of_parentNext_some next] at loc
  exact k ((List.suffix_cons _ _).trans loc) fin

/-- The spine of a node of `nd`'s spine is a suffix of `nd`'s. -/
theorem spine_suffix_of_mem {nd mid : Frame.Run.Node} (mem : mid ∈ Frame.Run.spine nd.run) :
    Frame.Run.spine mid.run <:+ Frame.Run.spine nd.run := by
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem mem
  rw [Blanc.Chain.spine_drop nd.run j mid (by rw [List.getElem?_eq_getElem hj, hjx])]
  exact List.drop_suffix _ _

/-- `Ends` passes back to any node whose spine holds the later one. -/
theorem Ends.of_mem {nd mid : Frame.Run.Node} {e e' : Option Frame.Run.Node}
    (mem : mid ∈ Frame.Run.spine nd.run) (k : Ends F Q mid e) : Ends F Q nd e' :=
  fun loc fin => k ((spine_suffix_of_mem mem).trans loc) fin

/-- `Ends` at a node of the spine of a node of `F`'s spine, once `F` finished. -/
theorem Ends.apply {nd x : Frame.Run.Node} {e : Option Frame.Run.Node} (h : Ends F Q x e)
    (mem : x ∈ Frame.Run.spine nd.run) (loc : Frame.Run.spine nd.run <:+ Frame.Run.spine F.run)
    (fin : Frame.rawFinished F.exit = true) : Q :=
  h ((spine_suffix_of_mem mem).trans loc) fin

/-- The frame's last node, if it does not finish the frame, satisfies `Ends`. -/
theorem Ends.last {nd : Frame.Run.Node} {e : Option Frame.Run.Node} (last : nd.parentNext = none)
    (notFin : IsFinishNode nd = false) : Ends F Q nd e := fun loc fin => by
  obtain ⟨n, hn, hf⟩ := finish_mem_of_suffix loc fin
  rw [spine_of_parentNext_none last] at hn
  cases List.mem_singleton.mp hn
  rw [notFin] at hf
  cases hf

instance : SpineStep (Ends F Q) where
  step _ _ _ next k := Ends.cons next k

instance : SpineCut (Ends F Q) where
  cut hop quiet _ last := Ends.last last
    (not_finish_of_op hop (fun _ h => by rw [Option.some.inj h] at quiet; cases quiet))

/-- A region that finishes nothing gives `Ends`. -/
theorem Ends.of_finishAhead {C : Frame.Run.Node → Spawn → Prop} {nd : Frame.Run.Node}
    {e : Option Frame.Run.Node} (h : FinishAhead (fun _ => False) C nd e) : Ends F Q nd e :=
  fun loc fin => by
    obtain ⟨n, hn, hf⟩ := finish_mem_of_suffix loc fin
    exact ((h n hn).1 hf).elim

/-- `Ends` of a true proposition. -/
theorem Ends.of_true {nd : Frame.Run.Node} {e : Option Frame.Run.Node} (h : Q) : Ends F Q nd e :=
  fun _ _ => h

/-- `Ends` ignores the declared end. -/
theorem Ends.irr {nd : Frame.Run.Node} {e e' : Option Frame.Run.Node} (h : Ends F Q nd e) :
    Ends F Q nd e' := h

end

end Blanc.Lift
