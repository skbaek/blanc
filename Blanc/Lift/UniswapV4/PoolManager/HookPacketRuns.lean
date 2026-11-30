import Blanc.Lift.UniswapV4.PoolManager.HookPacketTrace

/-! # Straight-line packet builder runs -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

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
