import Blanc.Lift.UniswapV4.PoolManager.AfterSwapCopyTail

/-! # Observed afterSwap copy inputs and tail writes -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- Match the tail's actual writes and copy arguments to the selected call. -/
theorem afterSwap_copy_tail_fields {F call inner : Frame.Run.Node}
    {dest off len dst localRet ptr : U256} {suffix : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hc : call ∈ Frame.Run.spine F.run) (hp : call.start.pc = 0x3efb)
    (hnext : call.parentNext = some inner)
    (stack : call.start.state.stack = dest :: off :: len :: dst :: localRet :: ptr :: suffix) :
    ∃ head ∈ Frame.Run.spine F.run, head.start.pc = 0x3ee1 ∧
      head.start.state.stack = len :: off :: localRet :: ptr :: suffix ∧
      dst = ptr + Bytes.toU256 [0x01, 0x84] ∧ call ∈ Frame.Run.spine head.run ∧
      ∃ delta : U256, call.start.state.memory.ByteEq ((head.start.state.memory.write
        (ptr + Bytes.toU256 [0x01, 0x44]).toNat delta.toBytes).write
        (ptr + Bytes.toU256 [0x01, 0x64]).toNat (Bytes.toU256 [0x01, 0x60]).toBytes) := by
  have op : call.start.context.code.getOp call.start.pc = some (.jump .jump) := by
    rw [spine_context_of_mem hc, hcode, hp]
    exact op_jump (by decide +kernel)
  obtain ⟨_, ran, _, state⟩ := parentNext_jumpOp op hnext
  have burn := (jump_run stack ran).2.2
  have popped := burn.stack_eq
  rw [stack, state, List.singleton_append] at popped
  have innerStack := (List.cons.inj popped).2.symm
  have innerMem : inner.start.state.memory = call.start.state.memory := by
    rw [← state]
    exact burn.memory_eq
  obtain ⟨head, hh, hpHead, trace, reach⟩ := afterSwap_copy_tail_trace hcode hpc hc hp hnext stack
  obtain ⟨delta, wordAt⟩ := afterSwap_copy_tail_delta trace
  generalize hwords : head.start.state.stack = words at wordAt
  rcases words with _ | ⟨len', _ | ⟨off', _ | ⟨ret', _ | ⟨ptr', rest⟩⟩⟩⟩ <;>
    simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at wordAt
  obtain ⟨actual, writes⟩ := afterSwap_copy_tail_effect trace hwords wordAt
  have aligned := actual.symm.trans innerStack
  simp only [List.cons.injEq] at aligned
  obtain ⟨hOff, hLen, hDst, hRet, hPtr, hRest⟩ := aligned
  subst off'
  subst len'
  subst ret'
  subst ptr'
  subst rest
  exact ⟨head, hh, hpHead, hwords, hDst.symm, reach, delta, innerMem ▸ writes⟩

end Blanc.Lift.UniswapV4.PoolManager
