import Blanc.Lift.UniswapV4.PoolManager.DirectHookGuardChecks
import Blanc.Lift.UniswapV4.PoolManager.DonateHookHeader
import Blanc.Lift.UniswapV4.PoolManager.HookFreePtr
import Blanc.Lift.UniswapV4.PoolManager.HookPacketOrigin
import Blanc.Lift.UniswapV4.PoolManager.HookPacketReadSteps

/-! # The two donate callbacks load the original pool key's hook address -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def afterDonateLoadPath : List (Nat × NextOp) :=
  [
    (0x286c, .plain .mload),
    (0x286d, .plain (.swap 2)),
    (0x286e, .push (List.replicate 20 0xff) (by decide)),
    (0x2883, .plain (.dup 4)),
    (0x2884, .plain .and),
    (0x2885, .plain (.swap 3)),
    (0x2886, .plain (.dup 4)),
    (0x2887, .plain .caller),
    (0x2888, .plain .sub),
    (0x2889, .push [0x28, 0x97] (by decide))
  ]

private def beforeDonateLoadPath : List (Nat × NextOp) :=
  [
    (0x27af, .plain .mload),
    (0x27b0, .push (List.replicate 20 0xff) (by decide)),
    (0x27c5, .plain (.dup 1)),
    (0x27c6, .plain .and),
    (0x27c7, .plain (.swap 0)),
    (0x27c8, .plain (.dup 1)),
    (0x27c9, .plain .caller),
    (0x27ca, .plain .sub),
    (0x27cb, .push [0x29, 0x43] (by decide))
  ]

private def afterDonateFlagPath : List (Nat × NextOp) :=
  [
    (0x2898, .push [0x10] (by decide)),
    (0x289a, .plain .and),
    (0x289b, .push [0x28, 0xa5] (by decide))
  ]

private def beforeDonateFlagPath : List (Nat × NextOp) :=
  [
    (0x2944, .push [0x20] (by decide)),
    (0x2946, .plain .and),
    (0x2947, .push [0x29, 0x51] (by decide))
  ]

private def donateGuardTable : List (Nat × Nat) :=
  (0x2898, 0x2897) :: (0x2944, 0x2943) ::
    hookTraceTable 0x288c afterDonateLoadPath ++ hookTraceTable 0x27ce beforeDonateLoadPath ++
    hookTraceTable 0x289e afterDonateFlagPath ++ hookTraceTable 0x294a beforeDonateFlagPath

private theorem donateGuardTable_ok :
    startsAllAt (hookTracePredWindowOk 0x27b0 0x294a donateGuardTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem afterDonateLoadPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x27b0 0x294a donateGuardTable)
      0x288c afterDonateLoadPath = true := by decide +kernel

private theorem beforeDonateLoadPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x27b0 0x294a donateGuardTable)
      0x27ce beforeDonateLoadPath = true := by decide +kernel

private theorem afterDonateFlagPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x27b0 0x294a donateGuardTable)
      0x289e afterDonateFlagPath = true := by decide +kernel

private theorem beforeDonateFlagPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x27b0 0x294a donateGuardTable)
      0x294a beforeDonateFlagPath = true := by decide +kernel

private def donateMaskedHook (m : Memory) : U256 :=
  (m.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff))

private theorem afterDonate_compare_effect {load cmp : Frame.Run.Node} {addr x y z : U256} {rest : List U256}
    (trace : NextTrace (afterDonateLoadPath.map Prod.snd) load cmp)
    (stack : load.start.state.stack = addr :: x :: y :: z :: rest)
    (addrNat : addr.toNat = 0x120) :
    ∃ d w, cmp.start.state.stack = d :: w :: load.start.state.memory.wordAt 0x120 ::
      z :: x :: y :: donateMaskedHook load.start.state.memory :: rest ∧
      cmp.start.state.memory.ByteEq load.start.state.memory := by
  have memory := Memory.ByteEq.refl load.start.state.memory
  simp only [afterDonateLoadPath, List.map_cons, List.map_nil] at trace
  repeat step_hook_read
  change _ = cmp at trace
  subst cmp
  rw [addrNat] at stack
  exact ⟨_, _, stack, memory⟩

private theorem beforeDonate_compare_effect {load cmp : Frame.Run.Node} {addr : U256} {rest : List U256}
    (trace : NextTrace (beforeDonateLoadPath.map Prod.snd) load cmp)
    (stack : load.start.state.stack = addr :: rest)
    (addrNat : addr.toNat = 0x120) :
    ∃ d w, cmp.start.state.stack = d :: w :: load.start.state.memory.wordAt 0x120 ::
      donateMaskedHook load.start.state.memory :: rest ∧
      cmp.start.state.memory.ByteEq load.start.state.memory := by
  have memory := Memory.ByteEq.refl load.start.state.memory
  simp only [beforeDonateLoadPath, List.map_cons, List.map_nil] at trace
  repeat step_hook_read
  change _ = cmp at trace
  subst cmp
  rw [addrNat] at stack
  exact ⟨_, _, stack, memory⟩

private theorem afterDonate_flag_effect {first flag : Frame.Run.Node} {raw x y z hook : U256} {rest : List U256}
    (trace : NextTrace (afterDonateFlagPath.map Prod.snd) first flag)
    (stack : first.start.state.stack = raw :: x :: y :: z :: hook :: rest) :
    ∃ d w, flag.start.state.stack = d :: w :: x :: y :: z :: hook :: rest ∧
      flag.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [afterDonateFlagPath, List.map_cons, List.map_nil] at trace
  repeat step_hook_read
  change _ = flag at trace
  subst flag
  exact ⟨_, _, stack, memory⟩

private theorem beforeDonate_flag_effect {first flag : Frame.Run.Node} {raw hook : U256} {rest : List U256}
    (trace : NextTrace (beforeDonateFlagPath.map Prod.snd) first flag)
    (stack : first.start.state.stack = raw :: hook :: rest) :
    ∃ d w, flag.start.state.stack = d :: w :: hook :: rest ∧
      flag.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [beforeDonateFlagPath, List.map_cons, List.map_nil] at trace
  repeat step_hook_read
  change _ = flag at trace
  subst flag
  exact ⟨_, _, stack, memory⟩

private theorem afterDonate_target {F header : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hh : header ∈ Frame.Run.spine F.run) (hp : header.start.pc = 0x28a5)
    (reaches : ReachesHookCall header) :
    header.start.state.stack[3]? = some (donateMaskedHook header.start.state.memory) := by
  obtain ⟨flag, hf, flagNext, hpFlag, _, _, _, flagStack, _, _, headerStack, headerMem⟩ :=
    jumpIn_28a5_pred hcode hpc hh hp
  obtain ⟨first, hfirst, hpFirst, flagTrace⟩ :=
    hookNextTrace_back_window hcode hpc hf hpFlag donateGuardTable_ok afterDonateFlagPath_ok
  obtain ⟨arm, ha, armNext, hpArm⟩ := hookTrace_back_window donateGuardTable_ok hcode hpc hfirst
    (p := 0x2897) hpFirst (by decide +kernel)
  obtain ⟨cmp, hc, cmpNext, cmpSite⟩ := directHookGuard_pred (by decide : 0x2897 ∈ directHookGuardPcs)
    hcode hpc ha hpArm
  have hpCmp : cmp.start.pc = 0x288c := List.mem_singleton.mp cmpSite
  obtain ⟨load, hl, hpLoad, compareTrace⟩ :=
    hookNextTrace_back_window hcode hpc hc hpCmp donateGuardTable_ok afterDonateLoadPath_ok
  obtain ⟨_, _, cmpStack, cmpMem⟩ := hookPacket_jumpi_state hcode hc hpCmp cmpNext (by decide +kernel)
  obtain ⟨firstStack, firstMem⟩ := hookPacket_dest_state hcode ha hpArm armNext (by decide +kernel)
  have headerOn := spine_mem_spine_trans compareTrace.end_mem (spine_mem_spine_trans (hookPacketNext_mem cmpNext)
    (spine_mem_spine_trans (hookPacketNext_mem armNext)
      (spine_mem_spine_trans flagTrace.end_mem (hookPacketNext_mem flagNext))))
  have loadReach : ReachesHookCall load := by
    obtain ⟨endNode, endOn, endPc⟩ := reaches
    exact ⟨endNode, spine_mem_spine_trans headerOn endOn, endPc⟩
  have watch := memWatch_of_reachesHook hcode hpc hpot hl loadReach
  obtain ⟨addr, atAddr, addrNat⟩ := memWatch_const_at watch (idx := 0) (c := 0x120)
    fun ptr st checked => by
      rw [show load.start.pc = 0x286c from hpLoad] at checked
      simp only [watchPcOk, ite_eq_right (by decide : ¬ (0x286c : Nat) < 0x0623), Bool.and_eq_true] at checked
      exact checked.2
  have count := directHookGuard_stackDepth hcode hpc hl
  rw [hpLoad] at count
  change 4 ≤ load.start.state.stack.length at count
  generalize rawStack : load.start.state.stack = raw at count atAddr
  rcases raw with _ | ⟨addr', _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at count <;> try omega
  have sameAddr : addr' = addr := Option.some.inj atAddr
  rw [sameAddr] at rawStack
  obtain ⟨_, _, compared, compareMem⟩ := afterDonate_compare_effect compareTrace rawStack addrNat
  have armInputs := (List.cons.inj (List.cons.inj (cmpStack.symm.trans compared)).2).2
  obtain ⟨_, _, tested, testedMem⟩ := afterDonate_flag_effect flagTrace (firstStack.trans armInputs)
  have realHeader := headerStack.trans (List.cons.inj (List.cons.inj (flagStack.symm.trans tested)).2).2
  have keep : header.start.state.memory.ByteEq load.start.state.memory := by
    rw [headerMem]
    apply Memory.byteEq_trans testedMem
    rw [firstMem, cmpMem]
    exact compareMem
  rw [donateMaskedHook, Memory.wordAt_eq_of_byteEq keep, realHeader] <;> rfl

private theorem beforeDonate_target {F header : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hh : header ∈ Frame.Run.spine F.run) (hp : header.start.pc = 0x2951)
    (reaches : ReachesHookCall header) :
    header.start.state.stack[0]? = some (donateMaskedHook header.start.state.memory) := by
  obtain ⟨flag, hf, flagNext, hpFlag, _, _, _, flagStack, _, _, headerStack, headerMem⟩ :=
    jumpIn_2951_pred hcode hpc hh hp
  obtain ⟨first, hfirst, hpFirst, flagTrace⟩ :=
    hookNextTrace_back_window hcode hpc hf hpFlag donateGuardTable_ok beforeDonateFlagPath_ok
  obtain ⟨arm, ha, armNext, hpArm⟩ := hookTrace_back_window donateGuardTable_ok hcode hpc hfirst
    (p := 0x2943) hpFirst (by decide +kernel)
  obtain ⟨cmp, hc, cmpNext, cmpSite⟩ := directHookGuard_pred (by decide : 0x2943 ∈ directHookGuardPcs)
    hcode hpc ha hpArm
  have hpCmp : cmp.start.pc = 0x27ce := List.mem_singleton.mp cmpSite
  obtain ⟨load, hl, hpLoad, compareTrace⟩ :=
    hookNextTrace_back_window hcode hpc hc hpCmp donateGuardTable_ok beforeDonateLoadPath_ok
  obtain ⟨_, _, cmpStack, cmpMem⟩ := hookPacket_jumpi_state hcode hc hpCmp cmpNext (by decide +kernel)
  obtain ⟨firstStack, firstMem⟩ := hookPacket_dest_state hcode ha hpArm armNext (by decide +kernel)
  have headerOn := spine_mem_spine_trans compareTrace.end_mem (spine_mem_spine_trans (hookPacketNext_mem cmpNext)
    (spine_mem_spine_trans (hookPacketNext_mem armNext)
      (spine_mem_spine_trans flagTrace.end_mem (hookPacketNext_mem flagNext))))
  have loadReach : ReachesHookCall load := by
    obtain ⟨endNode, endOn, endPc⟩ := reaches
    exact ⟨endNode, spine_mem_spine_trans headerOn endOn, endPc⟩
  have watch := memWatch_of_reachesHook hcode hpc hpot hl loadReach
  obtain ⟨addr, atAddr, addrNat⟩ := memWatch_const_at watch (idx := 0) (c := 0x120)
    fun ptr st checked => by
      rw [show load.start.pc = 0x27af from hpLoad] at checked
      simp only [watchPcOk, ite_eq_right (by decide : ¬ (0x27af : Nat) < 0x0623), Bool.and_eq_true] at checked
      exact checked.2
  obtain ⟨rest, stack⟩ : ∃ rest, load.start.state.stack = addr :: rest := by
    generalize rawStack : load.start.state.stack = raw at atAddr
    cases raw with
    | nil => simp only [List.getElem?_nil, reduceCtorEq] at atAddr
    | cons word rest =>
      have sameAddr : word = addr := Option.some.inj atAddr
      exact ⟨rest, by rw [sameAddr]⟩
  obtain ⟨_, _, compared, compareMem⟩ := beforeDonate_compare_effect compareTrace stack addrNat
  have armInputs := (List.cons.inj (List.cons.inj (cmpStack.symm.trans compared)).2).2
  obtain ⟨_, _, tested, testedMem⟩ := beforeDonate_flag_effect flagTrace (firstStack.trans armInputs)
  have realHeader := headerStack.trans (List.cons.inj (List.cons.inj (flagStack.symm.trans tested)).2).2
  have keep : header.start.state.memory.ByteEq load.start.state.memory := by
    rw [headerMem]
    apply Memory.byteEq_trans testedMem
    rw [firstMem, cmpMem]
    exact compareMem
  rw [donateMaskedHook, Memory.wordAt_eq_of_byteEq keep, realHeader] <;> rfl

/-- The concrete target word in each donate header is the masked key hook. -/
theorem donateHeader_target {F header : Frame.Run.Node} {after : Bool}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hh : header ∈ Frame.Run.spine F.run) (hp : header.start.pc = donateHeaderPc after)
    (reaches : ReachesHookCall header) :
    header.start.state.stack[(if after then 3 else 0)]? =
      some ((header.start.state.memory.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff))) := by
  cases after
  · exact beforeDonate_target hcode hpc hpot hh hp reaches
  · exact afterDonate_target hcode hpc hpot hh hp reaches

end Blanc.Lift.UniswapV4.PoolManager
