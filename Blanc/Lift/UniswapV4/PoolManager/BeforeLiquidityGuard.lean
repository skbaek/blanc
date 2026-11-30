import Blanc.Lift.UniswapV4.PoolManager.DirectHookGuardChecks
import Blanc.Lift.UniswapV4.PoolManager.HookFreePtr
import Blanc.Lift.UniswapV4.PoolManager.HookPacketReadSteps
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRuns

/-! # Pool key and sign checks before the liquidity callbacks -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

def beforeLiquidityMaskedHook (mem : Memory) : U256 :=
  (mem.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff))

/-- Read-only guard instructions preserve the masked hook word. -/
theorem beforeLiquidityMaskedHook_eq {A B : Memory} (keep : A.ByteEq B) :
    beforeLiquidityMaskedHook A = beforeLiquidityMaskedHook B := by
  unfold beforeLiquidityMaskedHook
  rw [Memory.wordAt_eq_of_byteEq keep]

private def loadPath : List (Nat × NextOp) :=
  [
    (0x1567, .plain .mload),
    (0x1568, .push (List.replicate 20 0xff) (by decide)),
    (0x157d, .plain (.dup 1)),
    (0x157e, .plain .and),
    (0x157f, .plain (.swap 0)),
    (0x1580, .plain (.dup 1)),
    (0x1581, .plain .caller),
    (0x1582, .plain .sub),
    (0x1583, .push [0x1e, 0xde] (by decide))
  ]

private def signPath : List (Nat × NextOp) :=
  [
    (0x1edf, .push [] (by decide)),
    (0x1ee0, .push [0x40] (by decide)),
    (0x1ee2, .plain (.dup 5)),
    (0x1ee3, .plain .add),
    (0x1ee4, .plain .mload),
    (0x1ee5, .plain .sgt),
    (0x1ee6, .plain (.dup 0)),
    (0x1ee7, .plain (.dup 0)),
    (0x1ee8, .plain (.swap 1)),
    (0x1ee9, .push [0x1f, 0xd6] (by decide))
  ]

private def positivePath : List (Nat × NextOp) :=
  [
    (0x1fd7, .plain .pop),
    (0x1fd8, .push [0x08, 0x00] (by decide)),
    (0x1fdb, .plain (.dup 2)),
    (0x1fdc, .plain .and),
    (0x1fdd, .plain .iszero),
    (0x1fde, .plain .iszero),
    (0x1fdf, .push [0x1e, 0xed] (by decide))
  ]

private def permissionPath : List (Nat × NextOp) :=
  [
    (0x1eee, .plain .iszero),
    (0x1eef, .push [0x1f, 0x6b] (by decide))
  ]

private def loadTable : List (Nat × Nat) := hookTraceTable 0x1586 loadPath

private def beforeLiquidityGuardTable : List (Nat × Nat) :=
  (0x1edf, 0x1ede) :: (0x1fd7, 0x1fd6) :: (0x1eee, 0x1eed) :: (0x1ef3, 0x1ef2) ::
    hookTraceTable 0x1eec signPath ++ hookTraceTable 0x1fe2 positivePath ++ hookTraceTable 0x1ef2 permissionPath

private theorem loadTable_ok :
    startsAllAt (hookTracePredWindowOk 0x1568 0x1586 loadTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem loadPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x1568 0x1586 loadTable) 0x1586 loadPath = true := by
  decide +kernel

private theorem guardTable_ok :
    startsAllAt (hookTracePredWindowOk 0x1edf 0x1fe2 beforeLiquidityGuardTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem signPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x1edf 0x1fe2 beforeLiquidityGuardTable)
      0x1eec signPath = true := by decide +kernel

private theorem positivePath_ok :
    nextTraceOk decT (hookTracePredWindow 0x1edf 0x1fe2 beforeLiquidityGuardTable)
      0x1fe2 positivePath = true := by decide +kernel

private theorem permissionPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x1edf 0x1fe2 beforeLiquidityGuardTable)
      0x1ef2 permissionPath = true := by decide +kernel

private theorem load_effect {first guard : Frame.Run.Node} {addr : U256} {rest : List U256}
    (trace : NextTrace (loadPath.map Prod.snd) first guard)
    (stack : first.start.state.stack = addr :: rest) (addrNat : addr.toNat = 0x120) :
    ∃ d w, guard.start.state.stack = d :: w :: first.start.state.memory.wordAt 0x120 ::
      beforeLiquidityMaskedHook first.start.state.memory :: rest ∧
      guard.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [loadPath, List.map_cons, List.map_nil] at trace
  repeat step_hook_guard
  change _ = guard at trace
  subst guard
  rw [addrNat] at stack
  exact ⟨_, _, stack, memory⟩

private theorem sign_effect {first gate : Frame.Run.Node} {raw hook off params : U256} {rest : List U256}
    (trace : NextTrace (signPath.map Prod.snd) first gate)
    (stack : first.start.state.stack = raw :: hook :: off :: params :: rest) :
    ∃ d w x y, gate.start.state.stack = d :: w :: x :: y :: raw :: hook :: off :: params :: rest ∧
      gate.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [signPath, List.map_cons, List.map_nil] at trace
  repeat step_hook_guard
  change _ = gate at trace
  subst gate
  exact ⟨_, _, _, _, stack, memory⟩

private theorem positive_effect {first jump : Frame.Run.Node} {x y raw hook : U256} {rest : List U256}
    (trace : NextTrace (positivePath.map Prod.snd) first jump)
    (stack : first.start.state.stack = x :: y :: raw :: hook :: rest) :
    ∃ d cond, jump.start.state.stack = d :: cond :: y :: raw :: hook :: rest ∧
      jump.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [positivePath, List.map_cons, List.map_nil] at trace
  repeat step_hook_guard
  change _ = jump at trace
  subst jump
  exact ⟨_, _, stack, memory⟩

private theorem permission_effect {first guard : Frame.Run.Node} {x y raw hook : U256} {rest : List U256}
    (trace : NextTrace (permissionPath.map Prod.snd) first guard)
    (stack : first.start.state.stack = x :: y :: raw :: hook :: rest) :
    ∃ d w, guard.start.state.stack = d :: w :: y :: raw :: hook :: rest ∧
      guard.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [permissionPath, List.map_cons, List.map_nil] at trace
  repeat step_hook_guard
  change _ = guard at trace
  subst guard
  exact ⟨_, _, stack, memory⟩

/-- Extend a proof of reaching the hook along an observed suffix of the same frame. -/
theorem beforeLiquidity_reaches_of_mem {x y : Frame.Run.Node}
    (on : y ∈ Frame.Run.spine x.run) (r : ReachesHookCall y) : ReachesHookCall x := by
  obtain ⟨entry, he, hp⟩ := r
  exact ⟨entry, spine_mem_spine_trans on he, hp⟩

private theorem beforeLiquidity_fromLoad {F sign : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hs : sign ∈ Frame.Run.spine F.run) (hp : sign.start.pc = 0x1ede) (reaches : ReachesHookCall sign) :
    ∃ raw off params len key pid sel tail,
      sign.start.state.stack = raw :: beforeLiquidityMaskedHook sign.start.state.memory ::
        off :: params :: len :: key :: pid :: sel :: tail := by
  obtain ⟨cmp, hc, next, sites⟩ := directHookGuard_pred (by decide : 0x1ede ∈ directHookGuardPcs)
    hcode hpc hs hp
  have hpCmp : cmp.start.pc = 0x1586 := List.mem_singleton.mp sites
  obtain ⟨load, hl, hpLoad, trace⟩ :=
    hookNextTrace_back_window hcode hpc hc hpCmp loadTable_ok loadPath_ok
  have loadReach := beforeLiquidity_reaches_of_mem
    (spine_mem_spine_trans trace.end_mem (hookPacketNext_mem next)) reaches
  have watch := memWatch_of_reachesHook hcode hpc hpot hl loadReach
  obtain ⟨addr, addrAt, addrNat⟩ := memWatch_const_at watch (idx := 0) (c := 0x120) fun ptr st checked => by
    rw [show load.start.pc = 0x1567 from hpLoad] at checked
    simp only [watchPcOk, ite_eq_right (by decide : ¬ (0x1567 : Nat) < 0x0623), Bool.and_eq_true] at checked
    exact checked.2
  have count := directHookGuard_stackDepth hcode hpc hl
  rw [hpLoad] at count
  change 7 ≤ load.start.state.stack.length at count
  generalize loadStack : load.start.state.stack = words at count addrAt
  rcases words with _ | ⟨addr', _ | ⟨off, _ | ⟨params, _ | ⟨len, _ | ⟨key, _ | ⟨pid, _ |
    ⟨sel, tail⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_nil, List.length_cons] at count <;> try omega
  have sameAddr : addr' = addr := Option.some.inj addrAt
  rw [sameAddr] at loadStack
  obtain ⟨_, _, loaded, kept⟩ := load_effect trace loadStack addrNat
  obtain ⟨_, _, popped, mem⟩ := hookPacket_jumpi_state hcode hc hpCmp next (by decide +kernel)
  have actual := (List.cons.inj (List.cons.inj (popped.symm.trans loaded)).2).2
  have same : beforeLiquidityMaskedHook sign.start.state.memory = beforeLiquidityMaskedHook load.start.state.memory := by
    rw [mem]
    exact beforeLiquidityMaskedHook_eq kept
  exact ⟨_, off, params, len, key, pid, sel, tail, by rw [same]; exact actual⟩

private theorem beforeLiquidity_afterSign {F guard out : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hg : guard ∈ Frame.Run.spine F.run) (hp : guard.start.pc = 0x1eec)
    (next : guard.parentNext = some out) (reaches : ReachesHookCall out) :
    ∃ x y raw off params len key pid sel tail,
      out.start.state.stack = x :: y :: raw :: beforeLiquidityMaskedHook out.start.state.memory ::
        off :: params :: len :: key :: pid :: sel :: tail := by
  obtain ⟨first, hf, hpFirst, trace⟩ :=
    hookNextTrace_back_window hcode hpc hg hp guardTable_ok signPath_ok
  obtain ⟨sign, hs, signNext, hpSign⟩ := hookTrace_back_window guardTable_ok hcode hpc hf
    (p := 0x1ede) hpFirst (by decide +kernel)
  have signReach := beforeLiquidity_reaches_of_mem (spine_mem_spine_trans (hookPacketNext_mem signNext)
    (spine_mem_spine_trans trace.end_mem (hookPacketNext_mem next))) reaches
  obtain ⟨raw, off, params, len, key, pid, sel, tail, inputs⟩ :=
    beforeLiquidity_fromLoad hcode hpc hpot hs hpSign signReach
  obtain ⟨stack, mem⟩ := hookPacket_dest_state hcode hs hpSign signNext (by decide +kernel)
  obtain ⟨_, _, x, y, checked, kept⟩ := sign_effect trace (stack.trans inputs)
  obtain ⟨_, _, popped, outMem⟩ := hookPacket_jumpi_state hcode hg hp next (by decide +kernel)
  have actual := (List.cons.inj (List.cons.inj (popped.symm.trans checked)).2).2
  have same : beforeLiquidityMaskedHook out.start.state.memory = beforeLiquidityMaskedHook sign.start.state.memory := by
    rw [outMem]
    apply beforeLiquidityMaskedHook_eq
    rw [← mem]
    exact kept
  exact ⟨x, y, raw, off, params, len, key, pid, sel, tail, by rw [same]; exact actual⟩

private theorem beforeLiquidity_permission_inputs {F permission : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hr : permission ∈ Frame.Run.spine F.run) (hp : permission.start.pc = 0x1eed)
    (reaches : ReachesHookCall permission) :
    ∃ x y raw off params len key pid sel tail,
      permission.start.state.stack = x :: y :: raw :: beforeLiquidityMaskedHook permission.start.state.memory ::
        off :: params :: len :: key :: pid :: sel :: tail := by
  obtain ⟨site, hs, next, sites⟩ := directHookGuard_pred (by decide : 0x1eed ∈ directHookGuardPcs)
    hcode hpc hr hp
  simp only [directHookGuardSites, List.mem_cons, List.not_mem_nil, or_false] at sites
  rcases sites with direct | viaPositive
  · exact beforeLiquidity_afterSign hcode hpc hpot hs direct next reaches
  · obtain ⟨first, hf, hpFirst, trace⟩ :=
      hookNextTrace_back_window hcode hpc hs viaPositive guardTable_ok positivePath_ok
    obtain ⟨arm, ha, armNext, hpArm⟩ := hookTrace_back_window guardTable_ok hcode hpc hf
      (p := 0x1fd6) hpFirst (by decide +kernel)
    obtain ⟨guard, hg, guardNext, guardSites⟩ := directHookGuard_pred (by decide : 0x1fd6 ∈ directHookGuardPcs)
      hcode hpc ha hpArm
    have hpGuard : guard.start.pc = 0x1eec := List.mem_singleton.mp guardSites
    have armReach := beforeLiquidity_reaches_of_mem (spine_mem_spine_trans (hookPacketNext_mem armNext)
      (spine_mem_spine_trans trace.end_mem (hookPacketNext_mem next))) reaches
    obtain ⟨x, y, raw, off, params, len, key, pid, sel, tail, args⟩ :=
      beforeLiquidity_afterSign hcode hpc hpot hg hpGuard guardNext armReach
    obtain ⟨stack, mem⟩ := hookPacket_dest_state hcode ha hpArm armNext (by decide +kernel)
    obtain ⟨_, cond, checked, kept⟩ := positive_effect trace (stack.trans args)
    obtain ⟨outStack, outMem⟩ := hookPacket_jump_state hcode hs viaPositive next (by decide +kernel) checked
    have same : beforeLiquidityMaskedHook permission.start.state.memory = beforeLiquidityMaskedHook arm.start.state.memory := by
      rw [outMem]
      apply beforeLiquidityMaskedHook_eq
      rw [← mem]
      exact kept
    exact ⟨cond, y, raw, off, params, len, key, pid, sel, tail, by rw [same]; exact outStack⟩

/-- Both outcomes at the first liquidity permission test retain the hook
address loaded from the original pool key and the unchanged ABI inputs. -/
theorem beforeLiquidity_afterPermission {F guard out : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hg : guard ∈ Frame.Run.spine F.run) (hp : guard.start.pc = 0x1ef2)
    (next : guard.parentNext = some out) (reaches : ReachesHookCall out) :
    ∃ x raw off params len key pid sel tail,
      out.start.state.stack = x :: raw :: beforeLiquidityMaskedHook out.start.state.memory ::
        off :: params :: len :: key :: pid :: sel :: tail := by
  obtain ⟨first, hf, hpFirst, trace⟩ :=
    hookNextTrace_back_window hcode hpc hg hp guardTable_ok permissionPath_ok
  obtain ⟨check, hc, checkNext, hpCheck⟩ := hookTrace_back_window guardTable_ok hcode hpc hf
    (p := 0x1eed) hpFirst (by decide +kernel)
  have checkReach := beforeLiquidity_reaches_of_mem (spine_mem_spine_trans (hookPacketNext_mem checkNext)
    (spine_mem_spine_trans trace.end_mem (hookPacketNext_mem next))) reaches
  obtain ⟨x, y, raw, off, params, len, key, pid, sel, tail, inputs⟩ :=
    beforeLiquidity_permission_inputs hcode hpc hpot hc hpCheck checkReach
  obtain ⟨stack, mem⟩ := hookPacket_dest_state hcode hc hpCheck checkNext (by decide +kernel)
  obtain ⟨_, _, checked, kept⟩ := permission_effect trace (stack.trans inputs)
  obtain ⟨_, _, popped, outMem⟩ := hookPacket_jumpi_state hcode hg hp next (by decide +kernel)
  have actual := (List.cons.inj (List.cons.inj (popped.symm.trans checked)).2).2
  have same : beforeLiquidityMaskedHook out.start.state.memory = beforeLiquidityMaskedHook check.start.state.memory := by
    rw [outMem]
    apply beforeLiquidityMaskedHook_eq
    rw [← mem]
    exact kept
  exact ⟨y, raw, off, params, len, key, pid, sel, tail, by rw [same]; exact actual⟩

/-- The add-liquidity header follows the fallthrough of the first permission test. -/
theorem beforeAddLiquidity_header_inputs {F header : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hh : header ∈ Frame.Run.spine F.run) (hp : header.start.pc = 0x1ef3)
    (reaches : ReachesHookCall header) :
    ∃ x raw off params len key pid sel tail,
      header.start.state.stack = x :: raw :: beforeLiquidityMaskedHook header.start.state.memory ::
        off :: params :: len :: key :: pid :: sel :: tail := by
  obtain ⟨guard, hg, next, hpGuard⟩ := hookTrace_back_window guardTable_ok hcode hpc hh
    (p := 0x1ef2) hp (by decide +kernel)
  exact beforeLiquidity_afterPermission hcode hpc hpot hg hpGuard next reaches

end Blanc.Lift.UniswapV4.PoolManager
