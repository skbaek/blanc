import Blanc.Lift.UniswapV4.PoolManager.HookCallIn3
import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn

/-!
# The way into the shared PoolManager hook helper

A helper entry at `0x3f25` follows one of three physical jumps. The jump
pops its destination and passes the remaining stack and memory to the
helper. This holds for every run of the manager frame.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem hookIn_closed : ScanClosed cert (fun pc stack => hookIn pc stack = true) allEntries := by
  refine scanClosed_of_batches _ allEntries_batches ?_
  intro entries member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact hookIn_b0
  · exact hookIn_b1
  · exact hookIn_b2
  · exact hookIn_b3
  · exact hookIn_b4
  · exact hookIn_b5
  · exact hookIn_b6
  · exact hookIn_b7
  · exact hookIn_b8
  · exact hookIn_b9
  · exact hookIn_b10
  · exact hookIn_b11

private theorem hookHelperSites_jump {pc : Nat} (h : hookHelperSites.contains pc = true) :
    code.getOp pc = some (.jump .jump) := by
  rw [List.contains_iff_mem] at h
  simp only [hookHelperSites, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact op_jump (by decide +kernel)

/-- The helper starts with the caller's stack after the jump destination and with its memory. -/
theorem hookHelper_pred {F entry : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (he : entry ∈ Frame.Run.spine F.run) (hentry : entry.start.pc = 0x3f25) :
    ∃ caller ∈ Frame.Run.spine F.run, caller.parentNext = some entry ∧
      hookHelperSites.contains caller.start.pc = true ∧
      (∃ dest, caller.start.state.stack = dest :: entry.start.state.stack ∧ dest.toNat = 0x3f25) ∧
      entry.start.state.memory = caller.start.state.memory := by
  obtain ⟨caller, hc, hnext, hsite, hjump⟩ := spine_jumpIn cert_check decT_apply hookIn_closed
    (by decide) hcode hpc he hentry (by decide)
  rcases hjump with ⟨hop, dest, rest, hstack, hdest⟩ | ⟨hop, _⟩
  · have hop' : caller.start.context.code.getOp caller.start.pc = some (.jump .jump) := by
      rw [spine_context_of_mem hc, hcode]
      exact hop
    obtain ⟨jr, hrun, _, hstate⟩ := parentNext_jumpOp hop' hnext
    obtain ⟨_, _, popped⟩ := jump_run hstack hrun
    have hpopped := popped.machine.stack
    change caller.start.state.stack = [dest] ++ jr.state.stack at hpopped
    rw [hstate] at hpopped
    exact ⟨caller, hc, hnext, hsite, ⟨dest, hpopped, hdest⟩,
      by rw [← hstate]; exact popped.machine.memory.symm⟩
  · rw [hookHelperSites_jump hsite] at hop
    cases hop

end Blanc.Lift.UniswapV4.PoolManager
