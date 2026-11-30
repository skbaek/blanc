import Blanc.Lift.ShuffleInputs
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRuns
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers

/-! # The afterSwap delta word and dynamic bytes offset -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

def afterSwapCopyPath : List (Nat × NextOp) :=
  [
    (0x3ee2, .plain (.dup 12)),
    (0x3ee3, .push [0x01, 0x44] (by decide)),
    (0x3ee6, .plain (.dup 5)),
    (0x3ee7, .plain .add),
    (0x3ee8, .plain .mstore),
    (0x3ee9, .push [0x01, 0x60] (by decide)),
    (0x3eec, .push [0x01, 0x64] (by decide)),
    (0x3eef, .plain (.dup 5)),
    (0x3ef0, .plain .add),
    (0x3ef1, .plain .mstore),
    (0x3ef2, .push [0x01, 0x84] (by decide)),
    (0x3ef5, .plain (.dup 4)),
    (0x3ef6, .plain .add),
    (0x3ef7, .plain (.swap 1)),
    (0x3ef8, .push [0x30, 0x6c] (by decide))
  ]

private def afterSwapCopyTable : List (Nat × Nat) :=
  (0x3ee2, 0x3ee1) :: hookTraceTable 0x3efb afterSwapCopyPath

private theorem afterSwapCopyTable_ok :
    startsAllAt (hookTracePredWindowOk 0x3ee2 0x3efb afterSwapCopyTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem afterSwapCopyPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x3ee2 0x3efb afterSwapCopyTable)
      0x3efb afterSwapCopyPath = true := by decide +kernel

/-- Recover the actual afterSwap copy setup through the jump into c44. -/
theorem afterSwap_copy_tail_trace {F call inner : Frame.Run.Node} {dest : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hc : call ∈ Frame.Run.spine F.run) (hp : call.start.pc = 0x3efb)
    (hn : call.parentNext = some inner) (stack : call.start.state.stack = dest :: rest) :
    ∃ head ∈ Frame.Run.spine F.run, head.start.pc = 0x3ee1 ∧
      SFunc.RunSpine cert head (.dest ((afterSwapCopyPath.map Prod.snd).foldr SFunc.next .ret))
        (some inner) ∧ call ∈ Frame.Run.spine head.run := by
  obtain ⟨head, hh, hpHead, walk, _, reach⟩ := hookTrace_dest_jumpSpine
    (startPc := 0x3ee1) afterSwapCopyTable_ok afterSwapCopyPath_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hcode hpc hc hp hn stack
  exact ⟨head, hh, hpHead, walk, reach⟩

/-- The afterSwap copy setup reads its delta word from the incoming stack. -/
theorem afterSwap_copy_tail_delta {head inner : Frame.Run.Node}
    (hs : SFunc.RunSpine cert head (.dest ((afterSwapCopyPath.map Prod.snd).foldr SFunc.next .ret))
      (some inner)) :
    ∃ delta, head.start.state.stack[12]? = some delta := by
  simp only [afterSwapCopyPath, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hs
  cases hs with
  | dest _ _ burn body =>
    cases body with
    | next _ dup _ _ _ =>
      obtain ⟨delta, read⟩ := step_dup_input dup
      rw [burn.stack_eq] at read
      exact ⟨delta, read⟩

/-- The tail writes the delta and dynamic offset then enters the copy with
destination `ptr + 0x184`. -/
theorem afterSwap_copy_tail_effect {head inner : Frame.Run.Node}
    {len off localRet ptr delta : U256} {suffix : List U256}
    (hs : SFunc.RunSpine cert head (.dest ((afterSwapCopyPath.map Prod.snd).foldr SFunc.next .ret))
      (some inner))
    (hst : head.start.state.stack = len :: off :: localRet :: ptr :: suffix)
    (hdelta : suffix[8]? = some delta) :
    inner.start.state.stack = off :: len :: (ptr + Bytes.toU256 [0x01, 0x84]) :: localRet :: ptr :: suffix ∧
    inner.start.state.memory.ByteEq ((head.start.state.memory.write
      (ptr + Bytes.toU256 [0x01, 0x44]).toNat delta.toBytes).write
      (ptr + Bytes.toU256 [0x01, 0x64]).toNat (Bytes.toU256 [0x01, 0x60]).toBytes) := by
  have hc : head.start.context = head.start.context := rfl
  have hm := Memory.ByteEq.refl head.start.state.memory
  have effect : SpineSeg (fun _ => True) (fun out =>
      out.start.state.stack = off :: len :: (ptr + Bytes.toU256 [0x01, 0x84]) :: localRet :: ptr :: suffix ∧
      out.start.state.memory.ByteEq ((head.start.state.memory.write
        (ptr + Bytes.toU256 [0x01, 0x44]).toNat delta.toBytes).write
        (ptr + Bytes.toU256 [0x01, 0x64]).toNat (Bytes.toU256 [0x01, 0x60]).toBytes))
      head (some inner) := by
    simp only [afterSwapCopyPath, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hs
    step_cps
    apply cps_dup hs hc hst hdelta hm
    intro nx hs hc hst hm
    step_cps_all
    apply cps_ret hs hst hm
    intro _ _ _ stack memory
    exact ⟨stack, memory⟩
  exact effect.2 inner rfl

end Blanc.Lift.UniswapV4.PoolManager
