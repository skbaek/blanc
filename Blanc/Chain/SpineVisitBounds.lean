import Blanc.Chain.HistoryFrameSizes
import Blanc.Chain.SpineBridgeFacts

/-! # Memory bounds on an entered frame, including calls that revert -/

namespace Blanc.Chain

open Jaune

/-- A node of a frame's spine is the node of one of the frame's visits. -/
theorem spine_visit_exists {F w : Frame.Run.Node} (found : w ∈ Frame.Run.spine F.run) :
    ∃ v : Frame.Run.Visit, v.node = w ∧ v ∈ Frame.Run.visits F.run := by
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp found
  have inSpine : i < (Frame.Run.spine F.run).length := (List.getElem?_eq_some_iff.mp atIndex).1
  have inOffsets : i < (spinePos F.run).length := by rwa [spinePos_length]
  have atOffset := List.getElem?_eq_getElem inOffsets
  have atEvent := (spine_events F.run [] true true [] 0 i w _ atIndex atOffset).1
  exact ⟨spineVisit w [] true true [] i, rfl,
    List.mem_filterMap.mpr ⟨.visit (spineVisit w [] true true [] i), List.mem_of_getElem? atEvent, rfl⟩⟩

/-- Each node on the entered frame's spine inherits the entry memory bound. -/
theorem entered_spine_memoryPotential_lt {F : Frame.Run.Node} (entered : F.start.Entered)
    (noStateGas : F.start.context.block.rules.stateGas = none) :
    ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63 := by
  intro z hz
  obtain ⟨v, rfl, hv⟩ := spine_visit_exists hz
  exact (Frame.Run.visits_memoryPotential_le F.run noStateGas hv).trans_lt
    (entered_memoryPotential_lt entered)

end Blanc.Chain
