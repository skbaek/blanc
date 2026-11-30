import Blanc.Lift.UniswapV4.PoolManager.BeforeLiquidityGuard
import Blanc.Lift.UniswapV4.PoolManager.HookPacketOrigin

/-! # The remove-liquidity permission checks before packet assembly -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def removeCheckPath : List (Nat × NextOp) :=
  [
    (0x1f6c, .plain .iszero),
    (0x1f6d, .plain (.swap 0)),
    (0x1f6e, .plain (.dup 1)),
    (0x1f6f, .push [0x1f, 0xc8] (by decide))
  ]

private def removeEnabledPath : List (Nat × NextOp) :=
  [
    (0x1fc9, .push [0x02, 0x00] (by decide)),
    (0x1fcc, .plain (.swap 1)),
    (0x1fcd, .plain .pop),
    (0x1fce, .plain .and),
    (0x1fcf, .plain .iszero),
    (0x1fd0, .plain .iszero),
    (0x1fd1, .plain (.dup 7)),
    (0x1fd2, .push [0x1f, 0x73] (by decide))
  ]

private def removeFlagPath : List (Nat × NextOp) :=
  [
    (0x1f74, .plain .pop),
    (0x1f75, .push [0x1f, 0x7f] (by decide))
  ]

private def removeTable : List (Nat × Nat) :=
  (0x1f6c, 0x1f6b) :: (0x1fc9, 0x1fc8) :: (0x1f74, 0x1f73) ::
    hookTraceTable 0x1f72 removeCheckPath ++ hookTraceTable 0x1fd5 removeEnabledPath ++
    hookTraceTable 0x1f78 removeFlagPath

private theorem removeTable_ok :
    startsAllAt (hookTracePredWindowOk 0x1f6c 0x1fd5 removeTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem removeCheckPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x1f6c 0x1fd5 removeTable)
      0x1f72 removeCheckPath = true := by decide +kernel

private theorem removeEnabledPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x1f6c 0x1fd5 removeTable)
      0x1fd5 removeEnabledPath = true := by decide +kernel

private theorem removeFlagPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x1f6c 0x1fd5 removeTable)
      0x1f78 removeFlagPath = true := by decide +kernel

private theorem remove_check_effect {first last : Frame.Run.Node} {x raw hook : U256} {rest : List U256}
    (trace : NextTrace (removeCheckPath.map Prod.snd) first last)
    (stack : first.start.state.stack = x :: raw :: hook :: rest) :
    ∃ d w y, last.start.state.stack = d :: w :: raw :: y :: hook :: rest ∧
      last.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [removeCheckPath, List.map_cons, List.map_nil] at trace
  repeat step_hook_guard
  change _ = last at trace
  subst last
  exact ⟨_, _, _, stack, memory⟩

private theorem remove_enabled_effect {first last : Frame.Run.Node}
    {raw cond hook off params len key pid sel : U256} {tail : List U256}
    (trace : NextTrace (removeEnabledPath.map Prod.snd) first last)
    (stack : first.start.state.stack = raw :: cond :: hook :: off :: params :: len :: key :: pid :: sel :: tail) :
    ∃ d enabled, last.start.state.stack = d :: sel :: enabled :: hook ::
      off :: params :: len :: key :: pid :: sel :: tail ∧
      last.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [removeEnabledPath, List.map_cons, List.map_nil] at trace
  repeat step_hook_guard
  change _ = last at trace
  subst last
  exact ⟨_, _, stack, memory⟩

private theorem remove_flag_effect {first last : Frame.Run.Node} {x y hook : U256} {tail : List U256}
    (trace : NextTrace (removeFlagPath.map Prod.snd) first last)
    (stack : first.start.state.stack = x :: y :: hook :: tail) :
    ∃ d w, last.start.state.stack = d :: w :: hook :: tail ∧
      last.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [removeFlagPath, List.map_cons, List.map_nil] at trace
  repeat step_hook_guard
  change _ = last at trace
  subst last
  exact ⟨_, _, stack, memory⟩

private theorem beforeLiquidity_afterRemoveCheck {F check out : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hc : check ∈ Frame.Run.spine F.run) (hp : check.start.pc = 0x1f72)
    (next : check.parentNext = some out) (reaches : ReachesHookCall out) :
    ∃ raw cond off params len key pid sel tail,
      out.start.state.stack = raw :: cond :: beforeLiquidityMaskedHook out.start.state.memory ::
        off :: params :: len :: key :: pid :: sel :: tail := by
  obtain ⟨first, hf, hpFirst, trace⟩ :=
    hookNextTrace_back_window hcode hpc hc hp removeTable_ok removeCheckPath_ok
  obtain ⟨arm, ha, armNext, hpArm⟩ := hookTrace_back_window removeTable_ok hcode hpc hf
    (p := 0x1f6b) hpFirst (by decide +kernel)
  obtain ⟨prior, hprior, priorNext, sites⟩ := directHookGuard_pred (by decide : 0x1f6b ∈ directHookGuardPcs)
    hcode hpc ha hpArm
  have hpPrior : prior.start.pc = 0x1ef2 := List.mem_singleton.mp sites
  have armReach := beforeLiquidity_reaches_of_mem (spine_mem_spine_trans (hookPacketNext_mem armNext)
    (spine_mem_spine_trans trace.end_mem (hookPacketNext_mem next))) reaches
  obtain ⟨z, raw, off, params, len, key, pid, sel, tail, inputs⟩ :=
    beforeLiquidity_afterPermission hcode hpc hpot hprior hpPrior priorNext armReach
  obtain ⟨stack, mem⟩ := hookPacket_dest_state hcode ha hpArm armNext (by decide +kernel)
  obtain ⟨_, _, cond, effects, kept⟩ := remove_check_effect trace (stack.trans inputs)
  obtain ⟨_, _, popped, outMem⟩ := hookPacket_jumpi_state hcode hc hp next (by decide +kernel)
  have actual := (List.cons.inj (List.cons.inj (popped.symm.trans effects)).2).2
  have same : beforeLiquidityMaskedHook out.start.state.memory = beforeLiquidityMaskedHook arm.start.state.memory := by
    rw [outMem]
    apply beforeLiquidityMaskedHook_eq
    rw [← mem]
    exact kept
  exact ⟨raw, cond, off, params, len, key, pid, sel, tail, by rw [same]; exact actual⟩

private theorem beforeLiquidity_removeFlag_inputs {F flag : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hf : flag ∈ Frame.Run.spine F.run) (hp : flag.start.pc = 0x1f73)
    (reaches : ReachesHookCall flag) :
    ∃ x y off params len key pid sel tail,
      flag.start.state.stack = x :: y :: beforeLiquidityMaskedHook flag.start.state.memory ::
        off :: params :: len :: key :: pid :: sel :: tail := by
  obtain ⟨site, hs, next, sites⟩ := directHookGuard_pred (by decide : 0x1f73 ∈ directHookGuardPcs)
    hcode hpc hf hp
  simp only [directHookGuardSites, List.mem_cons, List.not_mem_nil, or_false] at sites
  rcases sites with direct | viaEnabled
  · exact beforeLiquidity_afterRemoveCheck hcode hpc hpot hs direct next reaches
  · obtain ⟨first, hfirst, hpFirst, trace⟩ :=
      hookNextTrace_back_window hcode hpc hs viaEnabled removeTable_ok removeEnabledPath_ok
    obtain ⟨enabled, he, enabledNext, hpEnabled⟩ := hookTrace_back_window removeTable_ok hcode hpc hfirst
      (p := 0x1fc8) hpFirst (by decide +kernel)
    obtain ⟨check, hc, checkNext, checkSites⟩ := directHookGuard_pred (by decide : 0x1fc8 ∈ directHookGuardPcs)
      hcode hpc he hpEnabled
    have hpCheck : check.start.pc = 0x1f72 := List.mem_singleton.mp checkSites
    have enabledReach := beforeLiquidity_reaches_of_mem (spine_mem_spine_trans (hookPacketNext_mem enabledNext)
      (spine_mem_spine_trans trace.end_mem (hookPacketNext_mem next))) reaches
    obtain ⟨raw, cond, off, params, len, key, pid, sel, tail, input⟩ :=
      beforeLiquidity_afterRemoveCheck hcode hpc hpot hc hpCheck checkNext enabledReach
    obtain ⟨stack, mem⟩ := hookPacket_dest_state hcode he hpEnabled enabledNext (by decide +kernel)
    obtain ⟨_, ok, effects, kept⟩ := remove_enabled_effect trace (stack.trans input)
    obtain ⟨actual, outMem⟩ := hookPacket_jump_state hcode hs viaEnabled next (by decide +kernel) effects
    have same : beforeLiquidityMaskedHook flag.start.state.memory = beforeLiquidityMaskedHook enabled.start.state.memory := by
      rw [outMem]
      apply beforeLiquidityMaskedHook_eq
      rw [← mem]
      exact kept
    exact ⟨sel, ok, off, params, len, key, pid, sel, tail, by rw [same]; exact actual⟩

/-- The observed remove-liquidity flag branch retains the original masked key
word as the first header argument. -/
theorem beforeRemoveLiquidity_header_inputs {F header : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hh : header ∈ Frame.Run.spine F.run) (hp : header.start.pc = 0x1f7f)
    (reaches : ReachesHookCall header) :
    ∃ off params len key pid sel tail,
      header.start.state.stack = beforeLiquidityMaskedHook header.start.state.memory ::
        off :: params :: len :: key :: pid :: sel :: tail := by
  obtain ⟨flag, hf, next, hpFlag, _, _, _, before, _, _, after, keptMem⟩ :=
    jumpIn_1f7f_pred hcode hpc hh hp
  obtain ⟨first, hfirst, hpFirst, trace⟩ :=
    hookNextTrace_back_window hcode hpc hf hpFlag removeTable_ok removeFlagPath_ok
  obtain ⟨start, hs, startNext, hpStart⟩ := hookTrace_back_window removeTable_ok hcode hpc hfirst
    (p := 0x1f73) hpFirst (by decide +kernel)
  have startReach := beforeLiquidity_reaches_of_mem (spine_mem_spine_trans (hookPacketNext_mem startNext)
    (spine_mem_spine_trans trace.end_mem (hookPacketNext_mem next))) reaches
  obtain ⟨x, y, off, params, len, key, pid, sel, tail, args⟩ :=
    beforeLiquidity_removeFlag_inputs hcode hpc hpot hs hpStart startReach
  obtain ⟨stack, mem⟩ := hookPacket_dest_state hcode hs hpStart startNext (by decide +kernel)
  obtain ⟨_, _, effects, kept⟩ := remove_flag_effect trace (stack.trans args)
  have actual := after.trans (List.cons.inj (List.cons.inj (before.symm.trans effects)).2).2
  have same : beforeLiquidityMaskedHook header.start.state.memory = beforeLiquidityMaskedHook start.start.state.memory := by
    rw [keptMem]
    apply beforeLiquidityMaskedHook_eq
    rw [← mem]
    exact kept
  exact ⟨off, params, len, key, pid, sel, tail, by rw [same]; exact actual⟩

end Blanc.Lift.UniswapV4.PoolManager
