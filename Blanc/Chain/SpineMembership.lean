import Blanc.Chain.SpineBridgeFacts

/-! # Event membership for a frame and for nodes of its spine -/

namespace Blanc.Chain

open Jaune

/-- The initial visit belongs to the frame's events at any enclosing path and offset. -/
theorem head_visit_mem {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept fs : Bool) (enc : List CallContext)
    (counter : Nat) :
    Frame.Run.Event.visit ⟨⟨r, out, t⟩, path, kept, fs, enc⟩ ∈
      Frame.Run.eventsFrom t path kept fs enc counter := by
  cases t <;> rw [Frame.Run.eventsFrom] <;> exact List.mem_cons_self

/-- Each spine node occurs as a visit of the frame, including after a nested call. -/
theorem spine_event_exists {F w : Frame.Run.Node} (found : w ∈ Frame.Run.spine F.run) :
    ∃ v : Frame.Run.Visit, v.node = w ∧ Frame.Run.Event.visit v ∈ Frame.Run.events F.run := by
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp found
  have inSpine : i < (Frame.Run.spine F.run).length := (List.getElem?_eq_some_iff.mp atIndex).1
  have inOffsets : i < (spinePos F.run).length := by rwa [spinePos_length]
  have atOffset := List.getElem?_eq_getElem inOffsets
  have atEvent := (spine_events F.run [] true true [] 0 i w _ atIndex atOffset).1
  exact ⟨spineVisit w [] true true [] i, rfl, List.mem_of_getElem? atEvent⟩

end Blanc.Chain
