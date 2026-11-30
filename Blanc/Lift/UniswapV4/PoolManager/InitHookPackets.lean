import Blanc.Lift.UniswapV4.PoolManager.HookAllocation
import Blanc.Lift.UniswapV4.PoolManager.HookPacketTrace

/-! # Packets using the shared initialization continuation

The initialization callbacks resume at `0x12aa` after the packet allocator.
The same continuation is reused by the liquidity callbacks, so the
allocator's concrete caller identifies the packet builder.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

def hookAllocator12aaSites : List (Nat × Nat) :=
  [(0x12a9, 138), (0x138f, 138), (0x1f61, 138)]

private theorem hookAllocator12aa_closed :
    CallOriginClosed cert 0x12aa hookAllocator12aaSites allEntries := by
  refine callOriginClosed_of_batches _ allEntries_batches ?_
  intro batch member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide +kernel

private theorem hookAllocator12aa_only {p : Nat × Nat} (h : p ∈ hookAllocator12aaSites) : p.2 = 138 := by
  simp only [hookAllocator12aaSites, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

private def initHelperPreds : List (Nat × Nat) := [(0x12ab, 0x12aa), (0x12ae, 0x12ab)]

private theorem initHelperPreds_ok :
    startsAllAt (hookTracePredWindowOk 0x12ab 0x12ae initHelperPreds) 0
      (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem initHelperTrace_ok :
    nextTraceOk decT (hookTracePredWindow 0x12ab 0x12ae initHelperPreds) 0x12ae
      [(0x12ab, .push [0x3f, 0x25] (by decide))] = true := by
  decide +kernel

/-- The direct helper jump at `0x12ae` passes the exact stack and memory
returned by the shared packet allocator. -/
theorem initHook_fromAllocator {F caller entry : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hc : caller ∈ Frame.Run.spine F.run) (hcaller : caller.start.pc = 0x12ae)
    (hentry : caller.parentNext = some entry) :
    ∃ alloc ∈ Frame.Run.spine F.run, (alloc.start.pc, 138) ∈ hookAllocator12aaSites ∧
      ∃ (ptr size saved dest newPtr : U256) (rest : List U256),
        alloc.start.state.stack = dest :: ptr :: size :: saved :: rest ∧
        entry.start.state.stack = rest ∧
        entry.start.state.memory.ByteEq (alloc.start.state.memory.write 64 newPtr.toBytes) ∧
        entry ∈ Frame.Run.spine alloc.run := by
  obtain ⟨push, hpush, hpcPush, trace⟩ :=
    hookNextTrace_back_window hcode hpc hc hcaller initHelperPreds_ok initHelperTrace_ok
  change push.start.pc = 0x12ab at hpcPush
  obtain ⟨resume, hr, hnResume, hpResume⟩ :=
    hookTrace_back_window initHelperPreds_ok hcode hpc hpush hpcPush
      (p := 0x12aa) (by decide +kernel)
  have hopResume : resume.start.context.code.getOp resume.start.pc = some (.jump .jumpdest) := by
    rw [spine_context_of_mem hr, hcode, hpResume]
    exact op_jump (by decide +kernel)
  obtain ⟨_, runResume, _, stateResume⟩ := parentNext_jumpOp hopResume hnResume
  have resumeEffect := (jumpdest_run runResume).2.2
  obtain ⟨next, hnPush, _, ranPush, atCaller⟩ := trace
  change next = caller at atCaller
  subst next
  have pushEffect := step_push ranPush
  have callerStack : caller.start.state.stack = Bytes.toU256 [0x3f, 0x25] :: resume.start.state.stack := by
    rw [pushEffect.1, ← stateResume, resumeEffect.stack_eq]
  have hopCaller : caller.start.context.code.getOp caller.start.pc = some (.jump .jump) := by
    rw [spine_context_of_mem hc, hcode, hcaller]
    exact op_jump (by decide +kernel)
  obtain ⟨_, runCaller, _, stateCaller⟩ := parentNext_jumpOp hopCaller hentry
  obtain ⟨_, _, callerEffect⟩ := jump_run callerStack runCaller
  have returnedStack : entry.start.state.stack = resume.start.state.stack := by
    have effect := callerEffect.stack_eq
    rw [callerStack, List.singleton_append, stateCaller] at effect
    exact (List.cons.inj effect).2.symm
  have returnedMem : entry.start.state.memory = resume.start.state.memory := by
    rw [← stateCaller, callerEffect.memory_eq, pushEffect.2.1, ← stateResume, resumeEffect.memory_eq]
  obtain ⟨alloc, halloc, hsite, ptr, size, saved, dest, rest, allocStack, _, stack,
    newPtr, mem, _, _, hreach⟩ :=
    hookAllocator_of_return hookAllocator12aa_closed (fun _ => hookAllocator12aa_only)
      hcode hpc hr hpResume
  refine ⟨alloc, halloc, hsite, ptr, size, saved, dest, newPtr, rest, allocStack,
    returnedStack.trans stack, ?_, ?_⟩
  · rw [returnedMem]
    exact mem
  · apply spine_mem_spine_trans hreach
    rw [spine_of_parentNext_some hnResume, spine_of_parentNext_some hnPush, spine_of_parentNext_some hentry]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (spine_self_mem entry)))

end Blanc.Lift.UniswapV4.PoolManager
