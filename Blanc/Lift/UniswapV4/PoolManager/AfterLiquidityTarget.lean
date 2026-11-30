import Blanc.Lift.ShuffleInputs
import Blanc.Lift.UniswapV4.PoolManager.AfterLiquidityGuardChecks
import Blanc.Lift.UniswapV4.PoolManager.AfterLiquidityHeader
import Blanc.Lift.UniswapV4.PoolManager.HookFreePtr
import Blanc.Lift.UniswapV4.PoolManager.HookOriginIn
import Blanc.Lift.UniswapV4.PoolManager.HookPacketOrigin
import Blanc.Lift.UniswapV4.PoolManager.HookPacketReadSteps

/-! # Origin of the two after-liquidity call targets -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def targetLoadPath : List (Nat × NextOp) :=
[
    (0x182f, .push (List.replicate 20 0xff) (by decide)),
    (0x1844, .push [0x80] (by decide)),
    (0x1846, .plain (.dup 2)),
    (0x1847, .plain .add),
    (0x1848, .plain .mload),
    (0x1849, .plain .and),
    (0x184a, .push [0x38, 0x5b] (by decide))
  ]

private def dispatchShufflePath : List (Nat × NextOp) :=
  [
    (0x385c, .plain (.swap 3)),
    (0x385d, .plain (.swap 5)),
    (0x385e, .plain (.swap 0)),
    (0x385f, .plain (.swap 1)),
    (0x3860, .plain (.swap 2)),
    (0x3861, .plain (.swap 6)),
    (0x3862, .plain (.swap 4)),
    (0x3863, .push [] (by decide)),
    (0x3864, .plain (.swap 6))
  ]

private def callerComparePath : List (Nat × NextOp) :=
  [
    (0x3865, .push (List.replicate 20 0xff) (by decide)),
    (0x387a, .plain (.dup 6)),
    (0x387b, .plain .and),
    (0x387c, .plain .caller),
    (0x387d, .plain .eq),
    (0x387e, .push [0x39, 0xac] (by decide))
  ]

private def signPath : List (Nat × NextOp) :=
  [
    (0x3882, .plain (.dup 8)),
    (0x3883, .push [] (by decide)),
    (0x3884, .push [0x40] (by decide)),
    (0x3886, .plain (.dup 7)),
    (0x3887, .plain .add),
    (0x3888, .plain .mload),
    (0x3889, .plain .sgt),
    (0x388a, .push [] (by decide)),
    (0x388b, .plain .eq),
    (0x388c, .push [0x39, 0x3b] (by decide))
  ]

private def addFlagPath : List (Nat × NextOp) :=
  [
    (0x3890, .push [0x04, 0x00] (by decide)),
    (0x3893, .plain (.dup 7)),
    (0x3894, .plain .and),
    (0x3895, .push [0x38, 0xa2] (by decide))
  ]

private def removeFlagPath : List (Nat × NextOp) :=
  [
    (0x393c, .plain (.swap 5)),
    (0x393d, .plain (.swap 4)),
    (0x393e, .plain (.swap 3)),
    (0x393f, .plain (.swap 2)),
    (0x3940, .plain (.swap 1)),
    (0x3941, .plain (.swap 0)),
    (0x3942, .push [0x01, 0x00] (by decide)),
    (0x3945, .plain (.dup 6)),
    (0x3946, .plain .and),
    (0x3947, .push [0x39, 0x53] (by decide))
  ]

private def flagPath (add : Bool) : List (Nat × NextOp) :=
  if add then addFlagPath else removeFlagPath

private def dispatchPath : List (Nat × NextOp) := dispatchShufflePath ++ callerComparePath

private def targetLoadTable : List (Nat × Nat) := hookTraceTable 0x184d targetLoadPath

private def guardTable : List (Nat × Nat) :=
  (0x385c, 0x385b) :: (0x3882, 0x3881) :: (0x3890, 0x388f) :: (0x393c, 0x393b) ::
    hookTraceTable 0x3881 dispatchPath ++ hookTraceTable 0x388f signPath ++
    hookTraceTable 0x3898 addFlagPath ++ hookTraceTable 0x394a removeFlagPath

private theorem targetLoadTable_ok :
    startsAllAt (hookTracePredWindowOk 0x1844 0x184d targetLoadTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem targetLoadPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x1844 0x184d targetLoadTable)
      0x184d targetLoadPath = true := by decide +kernel

private theorem guardTable_ok :
    startsAllAt (hookTracePredWindowOk 0x385c 0x394a guardTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem dispatchPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x385c 0x394a guardTable)
      0x3881 dispatchPath = true := by decide +kernel

private theorem signPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x385c 0x394a guardTable) 0x388f signPath = true := by
  decide +kernel

private theorem addFlagPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x385c 0x394a guardTable) 0x3898 addFlagPath = true := by
  decide +kernel

private theorem removeFlagPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x385c 0x394a guardTable) 0x394a removeFlagPath = true := by
  decide +kernel

private theorem afterLiq_shuffle_effect {first last : Frame.Run.Node}
    {hook key params delta fees off len ret : U256} {rest : List U256}
    (trace : NextTrace (dispatchShufflePath.map Prod.snd) first last)
    (stack : first.start.state.stack = hook :: key :: params :: delta :: fees :: off :: len :: ret :: rest) :
    last.start.state.stack = fees :: off :: len :: key :: params :: hook :: ret :: 0 :: delta :: rest ∧
      last.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [dispatchShufflePath, List.map_cons, List.map_nil] at trace
  repeat step_hook_read
  change _ = last at trace
  subst last
  exact ⟨stack, memory⟩

private theorem afterLiq_compare_effect {first last : Frame.Run.Node}
    {fees off len key params hook ret zero delta : U256} {rest : List U256}
    (trace : NextTrace (callerComparePath.map Prod.snd) first last)
    (stack : first.start.state.stack = fees :: off :: len :: key :: params :: hook :: ret :: zero :: delta :: rest) :
    ∃ d w, last.start.state.stack = d :: w :: fees :: off :: len :: key :: params :: hook :: ret :: zero ::
      delta :: rest ∧ last.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [callerComparePath, List.map_cons, List.map_nil] at trace
  repeat step_hook_read
  change _ = last at trace
  subst last
  exact ⟨_, _, stack, memory⟩

private theorem afterLiq_sign_effect {first last : Frame.Run.Node}
    {fees off len key params hook ret zero delta : U256} {rest : List U256}
    (trace : NextTrace (signPath.map Prod.snd) first last)
    (stack : first.start.state.stack = fees :: off :: len :: key :: params :: hook :: ret :: zero :: delta :: rest) :
    ∃ d w, last.start.state.stack = d :: w :: delta :: fees :: off :: len :: key :: params :: hook :: ret ::
      zero :: delta :: rest ∧ last.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [signPath, List.map_cons, List.map_nil] at trace
  repeat step_hook_read
  change _ = last at trace
  subst last
  exact ⟨_, _, stack, memory⟩

private theorem afterLiq_flag_effect {first last : Frame.Run.Node} {add : Bool}
    {delta fees off len key params hook ret : U256} {rest : List U256}
    (trace : NextTrace ((flagPath add).map Prod.snd) first last)
    (stack : first.start.state.stack = delta :: fees :: off :: len :: key :: params :: hook :: ret :: 0 ::
      delta :: rest) :
    ∃ d w, last.start.state.stack = d :: w :: afterLiquidityHeaderStack add hook key params delta fees off len
      ret rest ∧ last.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  cases add <;> simp only [flagPath, removeFlagPath, addFlagPath, Bool.false_eq_true, if_false, if_true,
    List.map_cons, List.map_nil] at trace
  all_goals
    repeat step_hook_read
    change _ = last at trace
    subst last
    exact ⟨_, _, stack, memory⟩

private theorem afterLiq_flag_trace {F header : Frame.Run.Node} {add : Bool}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hh : header ∈ Frame.Run.spine F.run) (hp : header.start.pc = afterLiquidityHeaderPc add) :
    ∃ sign ∈ Frame.Run.spine F.run, sign.start.pc = 0x388f ∧
      ∃ first flag,
        (∃ d w, sign.start.state.stack = d :: w :: first.start.state.stack) ∧
        first.start.state.memory = sign.start.state.memory ∧
        NextTrace ((flagPath add).map Prod.snd) first flag ∧
        (∃ d w, flag.start.state.stack = d :: w :: header.start.state.stack) ∧
        header.start.state.memory = flag.start.state.memory ∧ header ∈ Frame.Run.spine sign.run := by
  cases add
  · obtain ⟨flag, hf, flagNext, hpFlag, d, w, rest, flagStack, _, _, headerStack, headerMem⟩ :=
      jumpIn_3953_pred hcode hpc hh hp
    obtain ⟨first, hfirst, hpFirst, trace⟩ :=
      hookNextTrace_back_window hcode hpc hf hpFlag guardTable_ok removeFlagPath_ok
    obtain ⟨arm, ha, armNext, hpArm⟩ :=
      hookTrace_back_window guardTable_ok hcode hpc hfirst (p := 0x393b) hpFirst (by decide +kernel)
    obtain ⟨sign, hs, hpSign, signNext⟩ := jumpIn_393b_pred hcode hpc ha hpArm
    obtain ⟨firstStack, firstMem⟩ := hookPacket_dest_state hcode ha hpArm armNext (by decide +kernel)
    obtain ⟨k, v, signStack, armMem⟩ :=
      hookPacket_jumpi_state hcode hs hpSign signNext (by decide +kernel)
    refine ⟨sign, hs, hpSign, first, flag, ⟨k, v, by rw [firstStack]; exact signStack⟩,
      firstMem.trans armMem, trace, ⟨d, w, by rw [headerStack]; exact flagStack⟩, headerMem, ?_⟩
    exact spine_mem_spine_trans (hookPacketNext_mem signNext)
      (spine_mem_spine_trans (hookPacketNext_mem armNext)
        (spine_mem_spine_trans trace.end_mem (hookPacketNext_mem flagNext)))
  · obtain ⟨flag, hf, flagNext, hpFlag, d, w, rest, flagStack, _, _, headerStack, headerMem⟩ :=
      jumpIn_38a2_pred hcode hpc hh hp
    obtain ⟨first, hfirst, hpFirst, trace⟩ :=
      hookNextTrace_back_window hcode hpc hf hpFlag guardTable_ok addFlagPath_ok
    obtain ⟨sign, hs, signNext, hpSign⟩ :=
      hookTrace_back_window guardTable_ok hcode hpc hfirst (p := 0x388f) hpFirst (by decide +kernel)
    obtain ⟨k, v, signStack, firstMem⟩ :=
      hookPacket_jumpi_state hcode hs hpSign signNext (by decide +kernel)
    exact ⟨sign, hs, hpSign, first, flag, ⟨k, v, signStack⟩, firstMem, trace,
      ⟨d, w, by rw [headerStack]; exact flagStack⟩, headerMem,
      spine_mem_spine_trans (hookPacketNext_mem signNext)
        (spine_mem_spine_trans trace.end_mem (hookPacketNext_mem flagNext))⟩

private theorem afterLiq_load_effect {F first jump dispatch : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hfirst : first ∈ Frame.Run.spine F.run) (hpFirst : first.start.pc = 0x182f)
    (trace : NextTrace (targetLoadPath.map Prod.snd) first jump)
    (reaches : dispatch ∈ Frame.Run.spine jump.run) (hookReach : ReachesHookCall dispatch) :
    ∃ d rest, jump.start.state.stack = d ::
      (jump.start.state.memory.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)) :: rest := by
  simp only [targetLoadPath, List.map_cons, List.map_nil] at trace
  obtain ⟨offsetNode, nextMask, opMask, pushMask, trace⟩ := trace
  obtain ⟨dupNode, nextOffset, opOffset, pushOffset, trace⟩ := trace
  obtain ⟨addNode, nextDup, opDup, dup, trace⟩ := trace
  obtain ⟨loadNode, nextAdd, opAdd, add, trace⟩ := trace
  have hpLoad : loadNode.start.pc = 0x1848 := by
    rw [(parentNext_nextOp opAdd nextAdd).2.1, (parentNext_nextOp opDup nextDup).2.1,
      (parentNext_nextOp opOffset nextOffset).2.1, (parentNext_nextOp opMask nextMask).2.1, hpFirst]
    decide
  have loadOn := spine_mem_spine_trans hfirst (spine_mem_spine_trans (hookPacketNext_mem nextMask)
    (spine_mem_spine_trans (hookPacketNext_mem nextOffset)
      (spine_mem_spine_trans (hookPacketNext_mem nextDup) (hookPacketNext_mem nextAdd))))
  have loadReach : ReachesHookCall loadNode := by
    obtain ⟨endNode, endOn, endPc⟩ := hookReach
    exact ⟨endNode, spine_mem_spine_trans trace.end_mem (spine_mem_spine_trans reaches endOn), endPc⟩
  have watch := memWatch_of_reachesHook hcode hpc hpot loadOn loadReach
  obtain ⟨addr, addrAt, addrNat⟩ := memWatch_const_at watch (idx := 0) (c := 0x120)
    fun ptr st checked => by
      rw [hpLoad] at checked
      simp only [watchPcOk, if_neg (by decide : ¬ (0x1848 : Nat) < 0x0623), Bool.and_eq_true] at checked
      exact checked.2
  obtain ⟨word, wordAt⟩ := step_dup_input dup
  have addInputs := (step_dup wordAt dup).1
  rw [(step_push pushOffset).1, (step_push pushMask).1] at addInputs
  have stack := (step_binary (op := .add) rfl addInputs add).1
  rw [stack] at addrAt
  have addrEq := Option.some.inj addrAt
  rw [addrEq] at stack
  have memory := Memory.ByteEq.refl loadNode.start.state.memory
  repeat step_hook_read
  change _ = jump at trace
  subst jump
  rw [addrNat, ← Memory.wordAt_eq_of_byteEq memory] at stack
  exact ⟨_, _, stack⟩

private theorem afterLiq_dispatch_words {F dispatch : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hd : dispatch ∈ Frame.Run.spine F.run) (hp : dispatch.start.pc = 0x385b) :
    ∃ hook key params delta fees off len ret rest,
      dispatch.start.state.stack = hook :: key :: params :: delta :: fees :: off :: len :: ret :: rest := by
  have count := afterLiquidity_dispatch_length hcode hpc hd hp
  generalize hwords : dispatch.start.state.stack = words at count
  rcases words with _ | ⟨hook, _ | ⟨key, _ | ⟨params, _ | ⟨delta, _ |
    ⟨fees, _ | ⟨off, _ | ⟨len, _ | ⟨ret, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at count <;> try omega
  exact ⟨hook, key, params, delta, fees, off, len, ret, rest, rfl⟩

/-- Recover the actual after-liquidity header inputs. The call target is
the masked hook word loaded from the pool key on the frame spine. -/
theorem afterLiquidity_header_inputs {F header : Frame.Run.Node} {add : Bool}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hh : header ∈ Frame.Run.spine F.run) (hp : header.start.pc = afterLiquidityHeaderPc add)
    (hookReach : ReachesHookCall header) :
    ∃ hook key params delta fees off len ret rest,
      header.start.state.stack = afterLiquidityHeaderStack add hook key params delta fees off len ret rest ∧
      hook = (header.start.state.memory.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)) := by
  obtain ⟨sign, hs, hpSign, arm, flag, ⟨_, _, signStack⟩, armMem, armTrace,
    ⟨_, _, flagStack⟩, flagMem, headerOn⟩ := afterLiq_flag_trace hcode hpc hh hp
  obtain ⟨fall, hf, hpFall, signTrace⟩ :=
    hookNextTrace_back_window hcode hpc hs hpSign guardTable_ok signPath_ok
  obtain ⟨cmp, hc, cmpNext, hpCmp⟩ :=
    hookTrace_back_window guardTable_ok hcode hpc hf (p := 0x3881) hpFall (by decide +kernel)
  obtain ⟨first, hi, hpFirst, dispatchTrace⟩ :=
    hookNextTrace_back_window hcode hpc hc hpCmp guardTable_ok dispatchPath_ok
  obtain ⟨dispatch, hd, destNext, hpDispatch⟩ :=
    hookTrace_back_window guardTable_ok hcode hpc hi (p := 0x385b) hpFirst (by decide +kernel)
  obtain ⟨firstStack, firstMem⟩ := hookPacket_dest_state hcode hd hpDispatch destNext (by decide +kernel)
  obtain ⟨_, _, cmpStack, cmpMem⟩ := hookPacket_jumpi_state hcode hc hpCmp cmpNext (by decide +kernel)
  obtain ⟨hook, key, params, delta, fees, off, len, ret, rest, args⟩ :=
    afterLiq_dispatch_words hcode hpc hd hpDispatch
  have dispatchOn := spine_mem_spine_trans (hookPacketNext_mem destNext)
    (spine_mem_spine_trans dispatchTrace.end_mem (spine_mem_spine_trans (hookPacketNext_mem cmpNext)
      (spine_mem_spine_trans signTrace.end_mem headerOn)))
  have dispatchReach : ReachesHookCall dispatch := by
    obtain ⟨endNode, endOn, endPc⟩ := hookReach
    exact ⟨endNode, spine_mem_spine_trans dispatchOn endOn, endPc⟩
  obtain ⟨j, hj, jNext, hpJ, _, _, jstack, _, dispatchStack, dispatchMem⟩ :=
    jumpIn_385b_pred hcode hpc hd hpDispatch
  obtain ⟨load, hl, hpLoad, loadTrace⟩ :=
    hookNextTrace_back_window hcode hpc hj hpJ targetLoadTable_ok targetLoadPath_ok
  obtain ⟨_, _, loaded⟩ := afterLiq_load_effect hcode hpc hpot hl hpLoad loadTrace
    (hookPacketNext_mem jNext) dispatchReach
  have loadedRest := (List.cons.inj (jstack.symm.trans loaded)).2
  have masked : hook = (dispatch.start.state.memory.wordAt 0x120).and
      (Bytes.toU256 (List.replicate 20 0xff)) := by
    rw [dispatchMem]
    exact (List.cons.inj ((dispatchStack.symm.trans args).symm.trans loadedRest)).1
  simp only [dispatchPath, List.map_append] at dispatchTrace
  obtain ⟨mid, shuffles, compare⟩ := dispatchTrace.split
  obtain ⟨midStack, midMem⟩ := afterLiq_shuffle_effect shuffles (firstStack.trans args)
  obtain ⟨_, _, cmpOutput, checkedMem⟩ := afterLiq_compare_effect compare midStack
  have fallStack := (List.cons.inj (List.cons.inj (cmpStack.symm.trans cmpOutput)).2).2
  obtain ⟨_, _, signOutput, signMem⟩ := afterLiq_sign_effect signTrace fallStack
  have armStack := (List.cons.inj (List.cons.inj (signStack.symm.trans signOutput)).2).2
  obtain ⟨_, _, flagOutput, testedMem⟩ := afterLiq_flag_effect (add := add) armTrace armStack
  have headerStack := (List.cons.inj (List.cons.inj (flagStack.symm.trans flagOutput)).2).2
  have keep : header.start.state.memory.ByteEq dispatch.start.state.memory := by
    rw [flagMem]
    apply Memory.byteEq_trans testedMem
    rw [armMem]
    apply Memory.byteEq_trans signMem
    rw [cmpMem]
    apply Memory.byteEq_trans checkedMem
    apply Memory.byteEq_trans midMem
    rw [firstMem]
    exact Memory.ByteEq.refl _
  exact ⟨hook, key, params, delta, fees, off, len, ret, rest, headerStack,
    by rw [Memory.wordAt_eq_of_byteEq keep]; exact masked⟩

end Blanc.Lift.UniswapV4.PoolManager
