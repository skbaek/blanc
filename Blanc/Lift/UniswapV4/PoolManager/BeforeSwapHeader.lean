import Blanc.Lift.UniswapV4.PoolManager.HookPacketTrace

/-! # The beforeSwap selector and key encoder

Recover the straight-line encoder from its observed jump into the shared
swap-parameter writer.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

def beforeSwapHeaderPath : List (Nat × NextOp) :=
  [
    (0x3b7f, .push [0x3c, 0x66] (by decide)),
    (0x3b82, .plain (.swap 2)),
    (0x3b83, .push [0x38, 0xef] (by decide)),
    (0x3b86, .push [0x3c, 0x60] (by decide)),
    (0x3b89, .plain (.swap 2)),
    (0x3b8a, .push [0x3c, 0x4c] (by decide)),
    (0x3b8d, .plain (.swap 4)),
    (0x3b8e, .push [0x40] (by decide)),
    (0x3b90, .plain .mload),
    (0x3b91, .plain (.swap 5)),
    (0x3b92, .plain (.dup 6)),
    (0x3b93, .plain (.swap 4)),
    (0x3b94, .push ([0x57, 0x5e, 0x24, 0xb4] ++ List.replicate 28 0) (by decide)),
    (0x3bb5, .push [0x20] (by decide)),
    (0x3bb7, .plain (.dup 7)),
    (0x3bb8, .plain .add),
    (0x3bb9, .plain .mstore),
    (0x3bba, .plain .caller),
    (0x3bbb, .push [0x24] (by decide)),
    (0x3bbd, .plain (.dup 7)),
    (0x3bbe, .plain .add),
    (0x3bbf, .plain .mstore),
    (0x3bc0, .push [0x3c, 0x16] (by decide)),
    (0x3bc3, .push [0x44] (by decide)),
    (0x3bc5, .plain (.dup 7)),
    (0x3bc6, .plain .add),
    (0x3bc7, .plain (.dup 12)),
    (0x3bc8, .push (List.replicate 20 0xff) (by decide)),
    (0x3bdd, .push [0x80] (by decide)),
    (0x3bdf, .plain (.dup 0)),
    (0x3be0, .plain (.swap 2)),
    (0x3be1, .plain (.dup 2)),
    (0x3be2, .plain (.dup 1)),
    (0x3be3, .plain .mload),
    (0x3be4, .plain .and),
    (0x3be5, .plain (.dup 5)),
    (0x3be6, .plain .mstore),
    (0x3be7, .plain (.dup 2)),
    (0x3be8, .push [0x20] (by decide)),
    (0x3bea, .plain (.dup 2)),
    (0x3beb, .plain .add),
    (0x3bec, .plain .mload),
    (0x3bed, .plain .and),
    (0x3bee, .push [0x20] (by decide)),
    (0x3bf0, .plain (.dup 6)),
    (0x3bf1, .plain .add),
    (0x3bf2, .plain .mstore),
    (0x3bf3, .push [0xff, 0xff, 0xff] (by decide)),
    (0x3bf7, .push [0x40] (by decide)),
    (0x3bf9, .plain (.dup 2)),
    (0x3bfa, .plain .add),
    (0x3bfb, .plain .mload),
    (0x3bfc, .plain .and),
    (0x3bfd, .push [0x40] (by decide)),
    (0x3bff, .plain (.dup 6)),
    (0x3c00, .plain .add),
    (0x3c01, .plain .mstore),
    (0x3c02, .push [0x60] (by decide)),
    (0x3c04, .plain (.dup 1)),
    (0x3c05, .plain .add),
    (0x3c06, .plain .mload),
    (0x3c07, .push [0x02] (by decide)),
    (0x3c09, .plain .signextend),
    (0x3c0a, .push [0x60] (by decide)),
    (0x3c0c, .plain (.dup 6)),
    (0x3c0d, .plain .add),
    (0x3c0e, .plain .mstore),
    (0x3c0f, .plain .add),
    (0x3c10, .plain .mload),
    (0x3c11, .plain .and),
    (0x3c12, .plain (.swap 1)),
    (0x3c13, .plain .add),
    (0x3c14, .plain .mstore)
  ]

private def beforeSwapHeaderTable : List (Nat × Nat) :=
  (0x3b7f, 0x3b7e) :: hookTraceTable 0x3c15 beforeSwapHeaderPath

private theorem beforeSwapHeaderTable_ok :
    startsAllAt (hookTracePredWindowOk 0x3b7f 0x3c15 beforeSwapHeaderTable) 0
      (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem beforeSwapHeaderPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x3b7f 0x3c15 beforeSwapHeaderTable)
      0x3c15 beforeSwapHeaderPath = true := by
  decide +kernel

/-- The actual instructions from the beforeSwap encoder to the shared
parameter encoder, as identified by the observed jump site. -/
theorem beforeSwap_header_trace {F jump params : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hjump : jump ∈ Frame.Run.spine F.run) (hjumpPc : jump.start.pc = 0x3c15)
    (hnext : jump.parentNext = some params) {dest : U256} {rest : List U256}
    (hstack : jump.start.state.stack = dest :: rest) :
    ∃ start ∈ Frame.Run.spine F.run, start.start.pc = 0x3b7e ∧
      SFunc.RunSpine cert start (.dest ((beforeSwapHeaderPath.map Prod.snd).foldr SFunc.next .ret))
        (some params) ∧ params ∈ Frame.Run.spine start.run := by
  obtain ⟨first, firstMem, firstPc, trace⟩ :=
    hookNextTrace_back_window hcode hpc hjump hjumpPc beforeSwapHeaderTable_ok beforeSwapHeaderPath_ok
  change first.start.pc = 0x3b7f at firstPc
  obtain ⟨start, startMem, startNext, startPc⟩ :=
    hookTrace_back_window beforeSwapHeaderTable_ok hcode hpc firstMem firstPc
      (p := 0x3b7e) (by decide +kernel)
  have opJump : jump.start.context.code.getOp jump.start.pc = some (.jump .jump) := by
    rw [spine_context_of_mem hjump, hcode, hjumpPc]
    exact op_jump (by decide +kernel)
  have opDest : start.start.context.code.getOp start.start.pc = some (.jump .jumpdest) := by
    rw [spine_context_of_mem startMem, hcode, startPc]
    exact op_jump (by decide +kernel)
  obtain ⟨_, run, _, state⟩ := parentNext_jumpOp opDest startNext
  refine ⟨start, startMem, startPc, .dest opDest startNext
    (by rw [← state]; exact (jumpdest_run run).2.2) (trace.toJumpSpine opJump hnext hstack), ?_⟩
  rw [spine_of_parentNext_some startNext]
  exact List.mem_cons_of_mem _ (spine_mem_spine_trans trace.end_mem
    (by rw [spine_of_parentNext_some hnext]; exact List.mem_cons_of_mem _ (spine_self_mem params)))


end Blanc.Lift.UniswapV4.PoolManager
