import Blanc.Chain.HistoryFrames
import Blanc.Chain.SegmentBridgeVisits
import Jaune.FrameRun.Entered

/-!
# The frame of a history visit, with its size facts

Contract-neutral facts about a history whose blocks run without state gas. Every actual visit lies on the
spine of an actual frame entry at or before it (`visit_on_spine`). That entry is entered
(`Frame.Running.Entered`), runs on a fork without state gas (`History.visit_noStateGas`), and every
node of its spine has memory potential below `2 ^ 63`: each visit's potential is within its root's
(`Frame.Run.visits_memoryPotential_le`), and an entered root's is below `2 ^ 63`. These are the
premises Blanc's frame-level bytecode theorems take.
-/

namespace Blanc.Chain

open Jaune

/-- An entered frame start has memory potential below `2 ^ 63`: its memory is empty and its gas is
below the block gas cap. -/
theorem entered_memoryPotential_lt {r : Frame.Running} (h : r.Entered) :
    Machine.memoryPotential r.state.machine < 2 ^ 63 := by
  unfold Machine.memoryPotential
  rw [h.memory, show calculateMemoryGasCost Memory.empty.size = 0 from rfl]
  exact h.gas

end Blanc.Chain

namespace Jaune

open Blanc.Chain

/-- Every actual visit of a history without state gas has memory potential below `2 ^ 63`. -/
theorem History.visit_memoryPotential_lt (hist : History) (hcov : hist.ForksSatisfy (fun f => f.ruleSet.stateGas = none)) {j : hist.Place}
    {v : Frame.Run.Visit} (hv : (hist.pt j).visit = some v) :
    Machine.memoryPotential v.node.start.state.machine < 2 ^ 63 := by
  obtain ⟨r, hr, root, hroot, hvisit⟩ := hist.visit_mem_roots hv
  have hmem : root ∈ hist.executions := by
    change root ∈ hist.runs.flatMap (fun r => r.body.executions)
    exact List.mem_flatMap.mpr ⟨r, hr, hroot⟩
  have hn : root.running.context.block.rules.stateGas = none := by
    rw [← Frame.Run.visits_block root.run hvisit]
    exact hist.visit_noStateGas hcov hv
  exact Nat.lt_of_le_of_lt (Frame.Run.visits_memoryPotential_le root.run hn hvisit)
    (entered_memoryPotential_lt (hist.executions_run_entered root hmem).2)

/-- Every frame entry of a history without state gas has every spine node's memory potential below
`2 ^ 63`. -/
theorem History.spine_memoryPotential_lt (hist : History) (hcov : hist.ForksSatisfy (fun f => f.ruleSet.stateGas = none)) {entry : hist.Place}
    {F : Frame.Run.Visit} (hentry : (hist.pt entry).visit = some F) (hstart : F.frameStart = true) :
    ∀ z ∈ Frame.Run.spine F.node.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63 := by
  intro z hz
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hz
  obtain ⟨hlen, placed, _⟩ :=
    spine_bridge hist entry.val (hist.pt entry) F (getElem?_pt hist entry) hentry hstart
  have bound : i < (spinePos F.node.run).length := by
    rw [hlen]
    exact (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨pt, hpt, hv, _⟩ := placed i z _ hi (List.getElem?_eq_getElem bound)
  have hplace := (List.getElem?_eq_some_iff.mp hpt).1
  have hv' : (hist.pt ⟨_, hplace⟩).visit = some (spineVisit z F.path F.kept true F.enclosing i) := by
    rw [pt_of_getElem? hpt hplace]
    exact hv
  exact hist.visit_memoryPotential_lt hcov hv'

/-- **The sized frame of a visit.** Every actual visit of a history without state gas lies on the spine of an
actual frame entry at or before it; the entry is entered, has no state gas, and every node of its
spine has memory potential below `2 ^ 63`. -/
theorem History.visit_sized_frame (hist : History) (hcov : hist.ForksSatisfy (fun f => f.ruleSet.stateGas = none)) {j : hist.Place}
    {v : Frame.Run.Visit} (hv : (hist.pt j).visit = some v) :
    ∃ (entryAt : hist.Place) (F : Frame.Run.Visit), entryAt ≤ j ∧ (hist.pt entryAt).visit = some F ∧
      F.frameStart = true ∧ v.node ∈ Frame.Run.spine F.node.run ∧ F.node.start.Entered ∧
      F.node.start.context.block.rules.stateGas = none ∧
      ∀ z ∈ Frame.Run.spine F.node.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63 := by
  obtain ⟨entryAt, F, offset, hsum, hentry, hstart, i, hi, -, -⟩ := visit_on_spine hist j v hv
  obtain ⟨r, hr, root, hroot, hvisit⟩ := hist.visit_mem_roots hentry
  have hmem : root ∈ hist.executions := by
    change root ∈ hist.runs.flatMap (fun r => r.body.executions)
    exact List.mem_flatMap.mpr ⟨r, hr, hroot⟩
  refine ⟨entryAt, F, ?_, hentry, hstart, List.mem_of_getElem? hi,
    Frame.Run.visits_entered root.run (hist.executions_run_entered root hmem).2 hvisit hstart,
    hist.visit_noStateGas hcov hentry, hist.spine_memoryPotential_lt hcov hentry hstart⟩
  change entryAt.val ≤ j.val
  omega

end Jaune
