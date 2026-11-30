import Blanc.Lift.ShuffleInputs
import Blanc.Lift.UniswapV4.PoolManager.HookFreePtr
import Blanc.Lift.UniswapV4.PoolManager.HookOriginIn
import Blanc.Lift.UniswapV4.PoolManager.HookPacketOrigin
import Blanc.Lift.UniswapV4.PoolManager.HookPacketReadSteps
import Blanc.Lift.UniswapV4.PoolManager.HookPacketTrace

/-! # Origin of the afterSwap call target -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem hookNext_mem {src dst : Frame.Run.Node} (next : src.parentNext = some dst) :
    dst ∈ Frame.Run.spine src.run := by
  rw [spine_of_parentNext_some next]
  exact List.mem_cons_of_mem _ (spine_self_mem dst)

private def afterSwapLoadPath : List (Nat × NextOp) :=
  [(0x0773, .push (List.replicate 20 0xff) (by decide)),
   (0x0788, .plain (.dup 10)),
   (0x0789, .plain .mload),
   (0x078a, .plain .and),
   (0x078b, .push [0x3d, 0x81] (by decide))]

private def afterSwapDispatchShuffles : List (Nat × NextOp) :=
  [(0x3d82, .plain (.swap 1)), (0x3d83, .plain (.swap 6)), (0x3d84, .plain (.swap 5)),
   (0x3d85, .plain (.swap 3)), (0x3d86, .plain (.swap 4)), (0x3d87, .plain (.swap 2)),
   (0x3d88, .plain (.swap 4))]

private def afterSwapDispatchCompare : List (Nat × NextOp) :=
  [(0x3d89, .push (List.replicate 20 0xff) (by decide)), (0x3d9e, .plain (.dup 3)),
   (0x3d9f, .plain .and), (0x3da0, .plain .caller), (0x3da1, .plain .eq),
   (0x3da2, .push [0x3f, 0x18] (by decide))]

private def afterSwapDispatchPath : List (Nat × NextOp) :=
  afterSwapDispatchShuffles ++ afterSwapDispatchCompare

private def afterSwapFlagPath : List (Nat × NextOp) :=
  [(0x3da6, .plain (.dup 4)), (0x3da7, .push [0x80] (by decide)), (0x3da9, .plain .sar),
   (0x3daa, .plain (.swap 4)), (0x3dab, .push [15] (by decide)), (0x3dad, .plain .signextend),
   (0x3dae, .plain (.swap 3)), (0x3daf, .plain (.dup 8)), (0x3db0, .push [0x40] (by decide)),
   (0x3db2, .plain (.dup 5)), (0x3db3, .plain .and), (0x3db4, .push [0x3e, 0x40] (by decide))]

private def loadTable : List (Nat × Nat) := hookTraceTable 0x078e afterSwapLoadPath

private def dispatchTable : List (Nat × Nat) :=
  (0x3d82, 0x3d81) :: (0x3da6, 0x3da5) ::
    hookTraceTable 0x3da5 afterSwapDispatchPath ++ hookTraceTable 0x3db7 afterSwapFlagPath

private theorem loadTable_ok :
    startsAllAt (hookTracePredWindowOk 0x0774 0x078e loadTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem dispatchTable_ok :
    startsAllAt (hookTracePredWindowOk 0x3d82 0x3db7 dispatchTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem loadPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x0774 0x078e loadTable) 0x078e afterSwapLoadPath = true := by
  decide +kernel

private theorem dispatchPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x3d82 0x3db7 dispatchTable)
      0x3da5 afterSwapDispatchPath = true := by decide +kernel

private theorem flagPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x3d82 0x3db7 dispatchTable) 0x3db7 afterSwapFlagPath = true := by
  decide +kernel

private theorem afterSwap_dispatch_shuffles {first last : Frame.Run.Node}
    {hook key params delta off len before ret : U256} {rest : List U256}
    (trace : NextTrace (afterSwapDispatchShuffles.map Prod.snd) first last)
    (stack : first.start.state.stack = hook :: key :: params :: delta :: off :: len :: before :: ret :: rest) :
    last.start.state.stack = off :: key :: hook :: len :: before :: delta :: ret :: params :: rest ∧
      last.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [afterSwapDispatchShuffles, List.map_cons, List.map_nil] at trace
  repeat step_hook_read
  change _ = last at trace
  subst last
  exact ⟨stack, memory⟩

private theorem afterSwap_dispatch_compare {first last : Frame.Run.Node}
    {off key hook : U256} {rest : List U256}
    (trace : NextTrace (afterSwapDispatchCompare.map Prod.snd) first last)
    (stack : first.start.state.stack = off :: key :: hook :: rest) :
    ∃ d w, last.start.state.stack = d :: w :: off :: key :: hook :: rest ∧
      last.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [afterSwapDispatchCompare, List.map_cons, List.map_nil] at trace
  repeat step_hook_read
  change _ = last at trace
  subst last
  exact ⟨_, _, stack, memory⟩

private theorem afterSwap_flag_effect {first last : Frame.Run.Node}
    {off key hook len before delta ret params : U256} {rest : List U256}
    (trace : NextTrace (afterSwapFlagPath.map Prod.snd) first last)
    (stack : first.start.state.stack = off :: key :: hook :: len :: before :: delta :: ret :: params :: rest) :
    ∃ d w unspec spec, last.start.state.stack = d :: w :: params :: len :: off :: key :: hook ::
      unspec :: spec :: delta :: ret :: params :: rest ∧
      last.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [afterSwapFlagPath, List.map_cons, List.map_nil] at trace
  repeat step_hook_read
  change _ = last at trace
  subst last
  exact ⟨_, _, _, _, stack, memory⟩

private theorem afterSwap_dispatch_inputs {first last : Frame.Run.Node}
    (trace : NextTrace (afterSwapDispatchPath.map Prod.snd) first last) :
    ∃ hook key params delta off len before ret rest,
      first.start.state.stack = hook :: key :: params :: delta :: off :: len :: before :: ret :: rest := by
  have enough : 8 ≤ first.start.state.stack.length := by
    simp only [afterSwapDispatchPath, afterSwapDispatchShuffles, List.cons_append,
      List.nil_append, List.map_cons] at trace
    obtain ⟨mid, _, _, step, second, _, _, swap, _⟩ := trace
    obtain ⟨x, tail, y, shape, input⟩ := step_swap_inputs step
    obtain ⟨z, words, w, midShape, midInput⟩ := step_swap_inputs swap
    have after := congrArg List.length (step_swap shape input step).1
    have before := congrArg List.length shape
    have middle := congrArg List.length midShape
    have index := (List.getElem?_eq_some_iff.mp midInput).1
    simp only [List.length_cons, List.length_set] at after before middle
    change 6 < words.length at index
    omega
  generalize hwords : first.start.state.stack = words at enough
  rcases words with _ | ⟨hook, _ | ⟨key, _ | ⟨params, _ | ⟨delta, _ |
    ⟨off, _ | ⟨len, _ | ⟨before, _ | ⟨ret, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at enough <;> try omega
  exact ⟨hook, key, params, delta, off, len, before, ret, rest, rfl⟩

private theorem afterSwap_load_effect {F first jump dispatch : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hfirst : first ∈ Frame.Run.spine F.run) (pcFirst : first.start.pc = 0x0773)
    (trace : NextTrace (afterSwapLoadPath.map Prod.snd) first jump)
    (reaches : dispatch ∈ Frame.Run.spine jump.run) (hookReach : ReachesHookCall dispatch) :
    ∃ d rest, jump.start.state.stack = d ::
      (jump.start.state.memory.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)) :: rest := by
  simp only [afterSwapLoadPath, List.map_cons, List.map_nil] at trace
  obtain ⟨dupNode, nextPush, pcPush, push, trace⟩ := trace
  obtain ⟨loadNode, nextDup, pcDup, dup, trace⟩ := trace
  have loadPc : loadNode.start.pc = 0x0789 := by
    rw [(parentNext_nextOp pcDup nextDup).2.1, (parentNext_nextOp pcPush nextPush).2.1, pcFirst]
    decide
  have loadOn := spine_mem_spine_trans
    (spine_mem_spine_trans hfirst (hookNext_mem nextPush)) (hookNext_mem nextDup)
  have loadReach : ReachesHookCall loadNode := by
    obtain ⟨endNode, endOn, endPc⟩ := hookReach
    exact ⟨endNode, spine_mem_spine_trans trace.end_mem (spine_mem_spine_trans reaches endOn), endPc⟩
  have watch := memWatch_of_reachesHook hcode hpc hpot loadOn loadReach
  obtain ⟨addr, addrAt, addrNat⟩ := memWatch_const_at watch (idx := 0) (c := 0x120)
    fun ptr st checked => by
      rw [loadPc] at checked
      simp only [watchPcOk, if_neg (by decide : ¬ (0x0789 : Nat) < 0x0623), Bool.and_eq_true] at checked
      exact checked.2
  obtain ⟨word, wordAt⟩ := step_dup_input dup
  have stack := (step_dup wordAt dup).1
  rw [(step_push push).1] at stack
  rw [stack] at addrAt
  have addrEq : word = addr := Option.some.inj addrAt
  rw [addrEq] at stack
  have memory := Memory.ByteEq.refl loadNode.start.state.memory
  repeat step_hook_read
  change _ = jump at trace
  subst jump
  rw [addrNat, ← Memory.wordAt_eq_of_byteEq memory] at stack
  exact ⟨_, _, stack⟩

/-- Recover the observed afterSwap header arguments and identify its target
as the masked hook field of the original pool key. -/
theorem afterSwap_header_inputs {F header : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hh : header ∈ Frame.Run.spine F.run) (hp : header.start.pc = 0x3e40)
    (hookReach : ReachesHookCall header) :
    ∃ params len off key hook unspec spec delta ret rest,
      header.start.state.stack = params :: len :: off :: key :: hook :: unspec :: spec :: delta :: ret :: params :: rest ∧
      hook = (header.start.state.memory.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)) := by
  obtain ⟨flag, hf, flagNext, hpFlag, dest, cond, headerRest, flagStack, _, _, headerStack, headerMem⟩ :=
    jumpIn_3e40_pred hcode hpc hh hp
  obtain ⟨arm, ha, hpArm, armTrace⟩ :=
    hookNextTrace_back_window hcode hpc hf hpFlag dispatchTable_ok flagPath_ok
  obtain ⟨cmp, hc, cmpNext, hpCmp⟩ :=
    hookTrace_back_window dispatchTable_ok hcode hpc ha (p := 0x3da5) hpArm (by decide +kernel)
  obtain ⟨first, hfirst, hpFirst, dispatchTrace⟩ :=
    hookNextTrace_back_window hcode hpc hc hpCmp dispatchTable_ok dispatchPath_ok
  obtain ⟨dispatch, hd, destNext, hpDispatch⟩ :=
    hookTrace_back_window dispatchTable_ok hcode hpc hfirst (p := 0x3d81) hpFirst (by decide +kernel)
  have destOp : dispatch.start.context.code.getOp dispatch.start.pc = some (.jump .jumpdest) := by
    rw [spine_context_of_mem hd, hcode, hpDispatch]
    exact op_jump (by decide +kernel)
  obtain ⟨_, ranDest, _, destState⟩ := parentNext_jumpOp destOp destNext
  have destBurn := (jumpdest_run ranDest).2.2
  have firstStack : first.start.state.stack = dispatch.start.state.stack := by
    rw [← destState]
    exact destBurn.stack_eq
  have firstMem : first.start.state.memory = dispatch.start.state.memory := by
    rw [← destState]
    exact destBurn.memory_eq
  have cmpOp : cmp.start.context.code.getOp cmp.start.pc = some (.jump .jumpi) := by
    rw [spine_context_of_mem hc, hcode, hpCmp]
    exact op_jump (by decide +kernel)
  obtain ⟨_, ranCmp, _, cmpState⟩ := parentNext_jumpOp cmpOp cmpNext
  obtain ⟨cmpDest, cmpCond, cmpRest, cmpStack⟩ := jumpi_run_words ranCmp
  obtain ⟨_, _, cmpBurn⟩ := jumpi_run cmpStack ranCmp
  have armStack : arm.start.state.stack = cmpRest := by
    rw [← cmpState]
    have burnt : cmp.start.state.stack = cmpDest :: cmpCond :: _ := cmpBurn.stack_eq
    exact (List.cons.inj (List.cons.inj (cmpStack.symm.trans burnt)).2).2.symm
  have armMem : arm.start.state.memory = cmp.start.state.memory := by
    rw [← cmpState]
    exact cmpBurn.memory_eq
  obtain ⟨hook, key, params, delta, off, len, before, ret, rest, inputs⟩ :=
    afterSwap_dispatch_inputs dispatchTrace
  have cmpOn := spine_mem_spine_trans (hookNext_mem destNext) dispatchTrace.end_mem
  have flagOn := spine_mem_spine_trans (hookNext_mem cmpNext) armTrace.end_mem
  have headerOn := spine_mem_spine_trans cmpOn (spine_mem_spine_trans flagOn (hookNext_mem flagNext))
  have dispatchReaches : ReachesHookCall dispatch := by
    obtain ⟨endNode, endOn, endPc⟩ := hookReach
    exact ⟨endNode, spine_mem_spine_trans headerOn endOn, endPc⟩
  obtain ⟨j, hj, jNext, hpJ, jd, jrest, jstack, _, dispatchStack, dispatchMem⟩ :=
    jumpIn_3d81_pred hcode hpc hd hpDispatch
  obtain ⟨load, hl, hpLoad, loadTrace⟩ :=
    hookNextTrace_back_window hcode hpc hj hpJ loadTable_ok loadPath_ok
  obtain ⟨_, _, loaded⟩ :=
    afterSwap_load_effect hcode hpc hpot hl hpLoad loadTrace (hookNext_mem jNext) dispatchReaches
  have dispatchInputs := dispatchStack.symm.trans (firstStack.symm.trans inputs)
  have loadedRest := (List.cons.inj (jstack.symm.trans loaded)).2
  have masked : hook = (dispatch.start.state.memory.wordAt 0x120).and
      (Bytes.toU256 (List.replicate 20 0xff)) := by
    rw [dispatchMem]
    exact (List.cons.inj (dispatchInputs.symm.trans loadedRest)).1
  simp only [afterSwapDispatchPath, List.map_append] at dispatchTrace
  obtain ⟨mid, shuffles, compare⟩ := dispatchTrace.split
  obtain ⟨midStack, midMem⟩ := afterSwap_dispatch_shuffles shuffles inputs
  obtain ⟨_, _, cmpOutput, cmpMem⟩ := afterSwap_dispatch_compare compare midStack
  have armInputs := armStack.trans (List.cons.inj (List.cons.inj (cmpStack.symm.trans cmpOutput)).2).2
  obtain ⟨_, _, unspec, spec, flagOutput, flagMem⟩ := afterSwap_flag_effect armTrace armInputs
  have headerInputs := headerStack.trans (List.cons.inj (List.cons.inj (flagStack.symm.trans flagOutput)).2).2
  have keep : header.start.state.memory.ByteEq dispatch.start.state.memory := by
    rw [headerMem]
    apply Memory.byteEq_trans flagMem
    rw [armMem]
    apply Memory.byteEq_trans cmpMem
    apply Memory.byteEq_trans midMem
    rw [firstMem]
    exact Memory.ByteEq.refl _
  exact ⟨params, len, off, key, hook, unspec, spec, delta, ret, rest, headerInputs,
    by rw [Memory.wordAt_eq_of_byteEq keep]; exact masked⟩

end Blanc.Lift.UniswapV4.PoolManager
