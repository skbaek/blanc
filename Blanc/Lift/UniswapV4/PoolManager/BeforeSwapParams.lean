import Blanc.Lift.UniswapV4.PoolManager.HookPacketTrace
import Blanc.Lift.UniswapV4.PoolManager.HookPacketOrigin
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers

/-! # The beforeSwap packet's swap-parameter words

The manager writes the direction, signed amount, and limit after the key
has been encoded. Recover these writes on the actual frame spine.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

def beforeSwapParamsPath : List (Nat × NextOp) :=
  [
    (0x3c17, .plain (.dup 0)),
    (0x3c18, .plain .mload),
    (0x3c19, .plain .iszero),
    (0x3c1a, .plain .iszero),
    (0x3c1b, .push [0xe4] (by decide)),
    (0x3c1d, .plain (.dup 7)),
    (0x3c1e, .plain .add),
    (0x3c1f, .plain .mstore),
    (0x3c20, .push [0x20] (by decide)),
    (0x3c22, .plain (.dup 1)),
    (0x3c23, .plain .add),
    (0x3c24, .plain .mload),
    (0x3c25, .push [0x01, 0x04] (by decide)),
    (0x3c28, .plain (.dup 7)),
    (0x3c29, .plain .add),
    (0x3c2a, .plain .mstore),
    (0x3c2b, .push [0x40] (by decide)),
    (0x3c2d, .plain .add),
    (0x3c2e, .plain .mload),
    (0x3c2f, .push (List.replicate 20 0xff) (by decide)),
    (0x3c44, .plain .and),
    (0x3c45, .push [0x01, 0x24] (by decide)),
    (0x3c48, .plain (.dup 6)),
    (0x3c49, .plain .add),
    (0x3c4a, .plain .mstore)
  ]

private def beforeSwapParamsTable : List (Nat × Nat) :=
  (0x3c17, 0x3c16) :: hookTraceTable 0x3c4b beforeSwapParamsPath

private theorem beforeSwapParamsTable_ok :
    startsAllAt (predOkT beforeSwapParamsTable) 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem beforeSwapParamsPath_ok :
    nextTraceOk decT (hookTracePred beforeSwapParamsTable) 0x3c4b beforeSwapParamsPath = true := by
  decide +kernel

private theorem swap_params_trace_fromJump {F jump head : Frame.Run.Node}
    {dest : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hjump : jump ∈ Frame.Run.spine F.run) (hjumpPc : jump.start.pc = 0x3c4b)
    (hnext : jump.parentNext = some head) (hjumpStack : jump.start.state.stack = dest :: rest) :
    ∃ start ∈ Frame.Run.spine F.run, start.start.pc = 0x3c16 ∧
      SFunc.RunSpine cert start (.dest ((beforeSwapParamsPath.map Prod.snd).foldr SFunc.next .ret))
        (some head) ∧ head ∈ Frame.Run.spine start.run := by
  obtain ⟨first, hfirst, hpFirst, htrace⟩ :=
    hookNextTrace_back hcode hpc hjump hjumpPc beforeSwapParamsTable_ok beforeSwapParamsPath_ok
  change first.start.pc = 0x3c17 at hpFirst
  obtain ⟨start, hstart, hpn, hpStart, hcStart⟩ :=
    spine_backT beforeSwapParamsTable_ok (hcode.trans code_eq_managerCode) hpc hfirst hpFirst
      (by decide) (p0 := 0x3c16) ⟨by decide, by decide +kernel⟩
  have hOpJump : jump.start.context.code.getOp jump.start.pc = some (.jump .jump) := by
    rw [spine_context_of_mem hjump, hcode, hjumpPc]
    exact op_jump (by decide +kernel)
  have hOpDest : start.start.context.code.getOp start.start.pc = some (.jump .jumpdest) := by
    rw [hcStart, hpStart, ← code_eq_managerCode]
    exact op_jump (by decide +kernel)
  obtain ⟨running, run, _, state⟩ := parentNext_jumpOp hOpDest hpn
  refine ⟨start, hstart, hpStart,
    .dest hOpDest hpn (by rw [← state]; exact (jumpdest_run run).2.2)
      (htrace.toJumpSpine hOpJump hnext hjumpStack), ?_⟩
  rw [spine_of_parentNext_some hpn]
  exact List.mem_cons_of_mem _ (spine_mem_spine_trans htrace.end_mem
    (by rw [spine_of_parentNext_some hnext]; exact List.mem_cons_of_mem _ (spine_self_mem head)))

/-- The actual tail that encodes the swap-parameter words then jumps to the
copy-argument block. -/
theorem beforeSwap_params_trace {F head : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hhead : head ∈ Frame.Run.spine F.run) (hpcHead : head.start.pc = 0x3c4c) :
    ∃ start ∈ Frame.Run.spine F.run, start.start.pc = 0x3c16 ∧
      SFunc.RunSpine cert start (.dest ((beforeSwapParamsPath.map Prod.snd).foldr SFunc.next .ret))
        (some head) ∧ head ∈ Frame.Run.spine start.run := by
  obtain ⟨jump, hjump, hn, hpcJump, dest, rest, stack, _, _, _⟩ :=
    jumpIn_3c4c_pred hcode hpc hhead hpcHead
  exact swap_params_trace_fromJump hcode hpc hjump hpcJump hn stack

/-- The same parameter writer reaches the afterSwap copy-argument block. -/
theorem afterSwap_params_trace {F head : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hhead : head ∈ Frame.Run.spine F.run) (hpcHead : head.start.pc = 0x3ee1) :
    ∃ start ∈ Frame.Run.spine F.run, start.start.pc = 0x3c16 ∧
      SFunc.RunSpine cert start (.dest ((beforeSwapParamsPath.map Prod.snd).foldr SFunc.next .ret))
        (some head) ∧ head ∈ Frame.Run.spine start.run := by
  obtain ⟨jump, hjump, hn, hpcJump, dest, rest, stack, _, _, _⟩ :=
    jumpIn_3ee1_pred hcode hpc hhead hpcHead
  exact swap_params_trace_fromJump hcode hpc hjump hpcJump hn stack

/-- The swap-parameter segment changes only its three packet words and removes
its parameter pointer and jump destination from the stack. -/
theorem beforeSwap_params_effect {nd head : Frame.Run.Node}
    {rawParams dest copyLen copyOff copyRet data : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.dest ((beforeSwapParamsPath.map Prod.snd).foldr SFunc.next .ret)) (some head))
    (hst : nd.start.state.stack = rawParams :: dest :: copyLen :: copyOff :: copyRet :: data :: rest) :
    ∃ a b c : U256, head.start.state.stack = copyLen :: copyOff :: copyRet :: data :: rest ∧
      head.start.state.memory.ByteEq (((nd.start.state.memory.write
        (data + Bytes.toU256 [0xe4]).toNat a.toBytes).write
        (data + Bytes.toU256 [0x01, 0x04]).toNat b.toBytes).write
        (data + Bytes.toU256 [0x01, 0x24]).toNat c.toBytes) := by
  have hc : nd.start.context = nd.start.context := rfl
  have hm := Memory.ByteEq.refl nd.start.state.memory
  have hseg : SpineSeg (fun _ => True)
      (fun out => ∃ a b c : U256, out.start.state.stack = copyLen :: copyOff :: copyRet :: data :: rest ∧
        out.start.state.memory.ByteEq (((nd.start.state.memory.write
          (data + Bytes.toU256 [0xe4]).toNat a.toBytes).write
          (data + Bytes.toU256 [0x01, 0x04]).toNat b.toBytes).write
          (data + Bytes.toU256 [0x01, 0x24]).toNat c.toBytes))
      nd (some head) := by
    simp only [beforeSwapParamsPath, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
      Prod.snd] at hs
    step_cps_all
    apply cps_ret hs hst hm
    intro out _ _ stack memory
    exact ⟨_, _, _, stack, memory⟩
  exact hseg.2 head rfl

/-- The first parameter duplication demands the six input words used by
the swap-parameter segment. -/
theorem beforeSwap_params_length {nd head : Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.dest ((beforeSwapParamsPath.map Prod.snd).foldr SFunc.next .ret)) (some head)) :
    6 ≤ nd.start.state.stack.length := by
  simp only [beforeSwapParamsPath, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    Prod.snd] at hs
  cases hs with
  | dest _ _ burn body =>
    cases body with
    | next _ dup0 _ _ body =>
      obtain ⟨params, readParams⟩ := step_dup_input dup0
      have dupEffect := step_dup readParams dup0
      cases body with
      | next _ load _ _ body =>
        have loadEffect := step_mload dupEffect.1 load
        cases body with
        | next _ zero1 _ _ body =>
          have zero1Effect := step_unary (op := .iszero) rfl loadEffect.1 zero1
          cases body with
          | next _ zero2 _ _ body =>
            have zero2Effect := step_unary (op := .iszero) rfl zero1Effect.1 zero2
            cases body with
            | next _ push _ _ body =>
              have pushEffect := step_push push
              cases body with
              | next _ dup7 _ _ _ =>
                obtain ⟨_, hget⟩ := step_dup_input dup7
                rw [pushEffect.1, zero2Effect.1, burn.stack_eq] at hget
                have hlen := (List.getElem?_eq_some_iff.mp hget).1
                simp only [List.length_cons] at hlen
                omega

/-- Read the parameter segment's inputs and memory effects from its observed
copy continuation. -/
theorem swap_params_fromHead {F head : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hhead : head ∈ Frame.Run.spine F.run) (hpcHead : head.start.pc = 0x3c4c ∨ head.start.pc = 0x3ee1)
    {copyLen copyOff copyRet data : U256} {rest : List U256}
    (hstack : head.start.state.stack = copyLen :: copyOff :: copyRet :: data :: rest) :
    ∃ start ∈ Frame.Run.spine F.run, start.start.pc = 0x3c16 ∧
      head ∈ Frame.Run.spine start.run ∧
      ∃ rawParams dest a b c : U256,
        start.start.state.stack = rawParams :: dest :: copyLen :: copyOff :: copyRet :: data :: rest ∧
        head.start.state.memory.ByteEq (((start.start.state.memory.write
          (data + Bytes.toU256 [0xe4]).toNat a.toBytes).write
          (data + Bytes.toU256 [0x01, 0x04]).toNat b.toBytes).write
          (data + Bytes.toU256 [0x01, 0x24]).toNat c.toBytes) := by
  obtain ⟨start, hStart, hPcStart, hs, hReach⟩ :=
    hpcHead.elim (beforeSwap_params_trace hcode hpc hhead) (afterSwap_params_trace hcode hpc hhead)
  have hlen := beforeSwap_params_length hs
  obtain ⟨stack, hstackStart⟩ : ∃ stack, start.start.state.stack = stack := ⟨_, rfl⟩
  rw [hstackStart] at hlen
  rcases stack with _ | ⟨rawParams, _ | ⟨dest, _ | ⟨len, _ | ⟨off, _ | ⟨ret, _ | ⟨ptr, tail⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  obtain ⟨a, b, c, hstackHead, hm⟩ := beforeSwap_params_effect hs hstackStart
  have hfields := hstackHead.symm.trans hstack
  simp only [List.cons.injEq] at hfields
  obtain ⟨hlen, hoff, hret, hptr, htail⟩ := hfields
  refine ⟨start, hStart, hPcStart, hReach, rawParams, dest, a, b, c, ?_, ?_⟩
  · rw [hstackStart, hlen, hoff, hret, hptr, htail]
  · rw [← hptr]
    exact hm

/-- Read the parameter segment's inputs and memory effects from its observed
copy continuation. -/
theorem beforeSwap_params_fromHead {F head : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hhead : head ∈ Frame.Run.spine F.run) (hpcHead : head.start.pc = 0x3c4c)
    {copyLen copyOff copyRet data : U256} {rest : List U256}
    (hstack : head.start.state.stack = copyLen :: copyOff :: copyRet :: data :: rest) :
    ∃ start ∈ Frame.Run.spine F.run, start.start.pc = 0x3c16 ∧
      head ∈ Frame.Run.spine start.run ∧
      ∃ rawParams dest a b c : U256,
        start.start.state.stack = rawParams :: dest :: copyLen :: copyOff :: copyRet :: data :: rest ∧
        head.start.state.memory.ByteEq (((start.start.state.memory.write
          (data + Bytes.toU256 [0xe4]).toNat a.toBytes).write
          (data + Bytes.toU256 [0x01, 0x04]).toNat b.toBytes).write
          (data + Bytes.toU256 [0x01, 0x24]).toNat c.toBytes) :=
  swap_params_fromHead hcode hpc hhead (.inl hpcHead) hstack

end Blanc.Lift.UniswapV4.PoolManager
