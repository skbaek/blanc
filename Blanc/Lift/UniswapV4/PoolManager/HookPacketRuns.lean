import Blanc.Lift.SpineJumpIn
import Blanc.Lift.UniswapV4.PoolManager.HookPacketTrace

/-! # Straight-line packet builder runs -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- A continuing step stays on the same frame spine. -/
theorem hookPacketNext_mem {src dst : Frame.Run.Node} (next : src.parentNext = some dst) :
    dst ∈ Frame.Run.spine src.run := by
  rw [spine_of_parentNext_some next]
  exact List.mem_cons_of_mem _ (spine_self_mem dst)

/-- A checked jump destination preserves the stack and memory at entry. -/
theorem hookPacket_dest_state {F src dst : Frame.Run.Node} {pc : Nat}
    (hcode : F.start.context.code = code) (hsrc : src ∈ Frame.Run.spine F.run)
    (hp : src.start.pc = pc) (next : src.parentNext = some dst)
    (decoded : jumpAtD decT pc .jumpdest = true) :
    dst.start.state.stack = src.start.state.stack ∧ dst.start.state.memory = src.start.state.memory := by
  have hop : src.start.context.code.getOp src.start.pc = some (.jump .jumpdest) := by
    rw [spine_context_of_mem hsrc, hcode, hp]
    exact op_jump decoded
  obtain ⟨_, run, _, state⟩ := parentNext_jumpOp hop next
  rw [← state]
  exact ⟨(jumpdest_run run).2.2.stack_eq, (jumpdest_run run).2.2.memory_eq⟩

/-- A checked unconditional jump forwards the stack after its destination. -/
theorem hookPacket_jump_state {F src dst : Frame.Run.Node} {pc : Nat} {dest : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (hsrc : src ∈ Frame.Run.spine F.run)
    (hp : src.start.pc = pc) (next : src.parentNext = some dst)
    (decoded : jumpAtD decT pc .jump = true)
    (stack : src.start.state.stack = dest :: rest) :
    dst.start.state.stack = rest ∧ dst.start.state.memory = src.start.state.memory := by
  have hop : src.start.context.code.getOp src.start.pc = some (.jump .jump) := by
    rw [spine_context_of_mem hsrc, hcode, hp]
    exact op_jump decoded
  obtain ⟨_, run, _, state⟩ := parentNext_jumpOp hop next
  have burned := (jump_run stack run).2.2
  have remaining := burned.stack_eq
  rw [stack, List.singleton_append] at remaining
  rw [← state]
  exact ⟨(List.cons.inj remaining).2.symm, burned.memory_eq⟩

/-- A checked conditional branch drops its destination and condition. -/
theorem hookPacket_jumpi_state {F src dst : Frame.Run.Node} {pc : Nat}
    (hcode : F.start.context.code = code) (hsrc : src ∈ Frame.Run.spine F.run)
    (hp : src.start.pc = pc) (next : src.parentNext = some dst)
    (decoded : jumpAtD decT pc .jumpi = true) :
    ∃ d w, src.start.state.stack = d :: w :: dst.start.state.stack ∧
      dst.start.state.memory = src.start.state.memory := by
  have hop : src.start.context.code.getOp src.start.pc = some (.jump .jumpi) := by
    rw [spine_context_of_mem hsrc, hcode, hp]
    exact op_jump decoded
  obtain ⟨_, run, _, state⟩ := parentNext_jumpOp hop next
  obtain ⟨d, w, rest, stack⟩ := jumpi_run_words run
  obtain ⟨_, _, keep⟩ := jumpi_run stack run
  refine ⟨d, w, ?_, ?_⟩ <;> rw [← state]
  · exact keep.stack_eq
  · exact keep.memory_eq

/-- Recover a packet segment from its destination through its observed
unconditional jump, treating the latter as the segment's local return. -/
theorem hookTrace_dest_jumpSpine {F jump after : Frame.Run.Node} {lo hi startPc lastPc : Nat}
    {table : List (Nat × Nat)} {path : List (Nat × NextOp)}
    (htable : startsAllAt (hookTracePredWindowOk lo hi table) 0
      (starts code.data.toList 0) code.data.toList = true)
    (htrace : nextTraceOk decT (hookTracePredWindow lo hi table) lastPc path = true)
    (hstart : hookTracePredWindow lo hi table ((path.head?.map Prod.fst).getD lastPc) startPc = true)
    (startDecoded : jumpAtD decT startPc .jumpdest = true)
    (jumpDecoded : jumpAtD decT lastPc .jump = true)
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hjump : jump ∈ Frame.Run.spine F.run) (hpJump : jump.start.pc = lastPc)
    (hnext : jump.parentNext = some after) {dest : U256} {rest : List U256}
    (hstack : jump.start.state.stack = dest :: rest) :
    ∃ start ∈ Frame.Run.spine F.run, start.start.pc = startPc ∧
      SFunc.RunSpine cert start (.dest ((path.map Prod.snd).foldr SFunc.next .ret))
        (some after) ∧ after ∈ Frame.Run.spine start.run ∧ jump ∈ Frame.Run.spine start.run := by
  obtain ⟨first, hfirst, hpFirst, trace⟩ :=
    hookNextTrace_back_window hcode hpc hjump hpJump htable htrace
  obtain ⟨start, startMem, startNext, hpStart⟩ :=
    hookTrace_back_window htable hcode hpc hfirst hpFirst hstart
  have opStart : start.start.context.code.getOp start.start.pc = some (.jump .jumpdest) := by
    rw [spine_context_of_mem startMem, hcode, hpStart]
    exact op_jump startDecoded
  have opJump : jump.start.context.code.getOp jump.start.pc = some (.jump .jump) := by
    rw [spine_context_of_mem hjump, hcode, hpJump]
    exact op_jump jumpDecoded
  obtain ⟨_, ran, _, state⟩ := parentNext_jumpOp opStart startNext
  have liesOn : jump ∈ Frame.Run.spine start.run := by
    rw [spine_of_parentNext_some startNext]
    exact List.mem_cons_of_mem _ trace.end_mem
  refine ⟨start, startMem, hpStart, .dest opStart startNext
    (by rw [← state]; exact (jumpdest_run ran).2.2) (trace.toJumpSpine opJump hnext hstack), ?_, liesOn⟩
  exact spine_mem_spine_trans liesOn (by
    rw [spine_of_parentNext_some hnext]
    exact List.mem_cons_of_mem _ (spine_self_mem after))

end Blanc.Lift.UniswapV4.PoolManager
