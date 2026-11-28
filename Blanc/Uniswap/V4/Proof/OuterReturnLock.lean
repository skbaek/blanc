import Blanc.Uniswap.V4.Proof.OuterReturnLockCaller
import Blanc.Uniswap.V4.Proof.NextWorldsHistory

/-! The stack's no-open-frame lock fact when an outermost manager frame returns. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

private theorem popped_visit_finishes {hist : History} {a : hist.Place} {v : Frame.Run.Visit}
    (hv : (hist.pt a).visit = some v) (hk : (hist.pt a).kept = true) (last : StaysIn v.node = false)
    (noSpawn : spawnOf v = none) : IsFinishNode v.node = true := by
  have kept := hk
  rw [(point_shape hist a).visitKept v hv, Bool.and_eq_true_iff] at kept
  have raw := hist.kept_visit_finished hv kept.1 kept.2
  rcases v with ⟨⟨r, out, run⟩, path, saved, start, enclosing⟩
  cases run with
  | halt step => rcases out with fault | ⟨output, s⟩ | ⟨output, s⟩ | ⟨reason, s⟩ <;> first | rfl | cases raw
  | next => cases last
  | callDone | callRan | callDoneEnd | callRanEnd => cases noSpawn

/-- A return from the outermost manager frame leaves the manager locked. -/
theorem outerReturnLocked (rule : FinishLocked) : OuterReturnLockedStatement := by
  intro hist tok bal p a b h locks coded outside active
  obtain ⟨ctx, hctx, hrun⟩ := active
  have dropped : ctx ∉ (hist.pt b).openFrames := by
    intro member
    rw [outside ctx member] at hrun
    cases hrun
  obtain ⟨v, hv, openB, last, noSpawn⟩ := h.pair.pops ctx h.kept hctx dropped
  have enclosing : ∀ c ∈ v.enclosing, RunsAs manager c = false := by rwa [← openB]
  have run : RunsAs manager v.node.start.context = true := by
    rw [visit_point hist a.val (hist.pt a) v (getElem?_pt hist a) hv] at hctx
    rcases List.mem_cons.mp hctx with rfl | inside
    · exact hrun
    · rw [openB] at dropped
      exact False.elim (dropped inside)
  have hfin := popped_visit_finishes hv h.kept last noSpawn
  have locked := outer_finishing_visit_locked h.rooted h.pa hv h.kept run hfin enclosing locks
    Owed.manager_code_statement rule
  rcases nextWorlds_history hist p a b h coded with ⟨words, _⟩ | ⟨_, _, _, transient, _⟩
  · exact (locked_words words).mpr locked
  · exact transient unlockedSlot

end Blanc.V4.Proof
