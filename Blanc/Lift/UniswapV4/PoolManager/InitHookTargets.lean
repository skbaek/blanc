import Blanc.Lift.UniswapV4.PoolManager.InitHookChecks
import Blanc.Lift.UniswapV4.PoolManager.HookPacketReadSteps
import Blanc.Lift.UniswapV4.PoolManager.HookPacketOrigin
import Blanc.Lift.UniswapV4.PoolManager.HookPacketTrace
import Blanc.Lift.UniswapV4.PoolManager.HookFreePtr

/-! # Targets of the initialization callbacks -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def keyMask : U256 := Bytes.toU256 (List.replicate 20 0xff)

private def maskGuardOps (dest : Bytes) (small : dest.length ≤ 32) : List NextOp :=
  [.plain .mload, .push (List.replicate 20 0xff) (by decide), .plain (.dup 1),
   .plain .and, .plain (.swap 0), .plain (.dup 1), .plain .caller,
   .plain .sub, .push dest small]

private def flagGuardOps (flag dest : Bytes) (smallFlag : flag.length ≤ 32) (smallDest : dest.length ≤ 32) :
    List NextOp := [.push flag smallFlag, .plain .and, .push dest smallDest]

private theorem maskGuard_effect {first last : Frame.Run.Node} {address : U256} {rest : List U256}
    {dest : Bytes} {small : dest.length ≤ 32}
    (trace : NextTrace (maskGuardOps dest small) first last)
    (stack : first.start.state.stack = address :: rest) :
    ∃ d condition,
      last.start.state.stack = d :: condition :: first.start.state.memory.wordAt address.toNat ::
        (first.start.state.memory.wordAt address.toNat).and keyMask :: rest ∧
      last.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [maskGuardOps] at trace
  repeat step_hook_read
  change _ = last at trace
  subst last
  exact ⟨_, _, stack, memory⟩

private theorem flagGuard_effect {first last : Frame.Run.Node} {raw target : U256} {rest : List U256}
    {flag dest : Bytes} {smallFlag : flag.length ≤ 32} {smallDest : dest.length ≤ 32}
    (trace : NextTrace (flagGuardOps flag dest smallFlag smallDest) first last)
    (stack : first.start.state.stack = raw :: target :: rest) :
    ∃ d condition, last.start.state.stack = d :: condition :: target :: rest ∧
      last.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [flagGuardOps] at trace
  repeat step_hook_read
  change _ = last at trace
  subst last
  exact ⟨_, _, stack, memory⟩

private theorem initGuard_inputs {F jump guard firstFlag : Frame.Run.Node} {jumpPc destPc : Nat}
    (hcode : F.start.context.code = code)
    (hjump : jump ∈ Frame.Run.spine F.run) (hjumpPc : jump.start.pc = jumpPc)
    (hguard : guard ∈ Frame.Run.spine F.run) (hguardPc : guard.start.pc = destPc)
    (jo : jumpAtD decT jumpPc .jumpi = true) (go : jumpAtD decT destPc .jumpdest = true)
    (hj : jump.parentNext = some guard) (hg : guard.parentNext = some firstFlag) :
    ∃ dest condition, jump.start.state.stack = dest :: condition :: firstFlag.start.state.stack ∧
      firstFlag.start.state.memory = jump.start.state.memory := by
  have jumpOp : jump.start.context.code.getOp jump.start.pc = some (.jump .jumpi) := by
    rw [spine_context_of_mem hjump, hcode, hjumpPc]
    exact op_jump jo
  have guardOp : guard.start.context.code.getOp guard.start.pc = some (.jump .jumpdest) := by
    rw [spine_context_of_mem hguard, hcode, hguardPc]
    exact op_jump go
  obtain ⟨_, ranJump, _, jumpState⟩ := parentNext_jumpOp jumpOp hj
  obtain ⟨_, ranGuard, _, guardState⟩ := parentNext_jumpOp guardOp hg
  obtain ⟨dest, condition, rest, inStack⟩ := jumpi_run_words ranJump
  have pop := (jumpi_run inStack ranJump).2.2
  have burn := (jumpdest_run ranGuard).2.2
  refine ⟨dest, condition, ?_, ?_⟩
  · rw [← guardState, burn.stack_eq, ← jumpState]
    exact pop.stack_eq
  · rw [← guardState, burn.memory_eq, ← jumpState]
    exact pop.memory_eq

private theorem initTarget_from_guards {load jump firstFlag flagJump header : Frame.Run.Node}
    {maskDest flagWord destWord : Bytes} {sm : maskDest.length ≤ 32}
    {sf : flagWord.length ≤ 32} {sd : destWord.length ≤ 32}
    {jumpDest jumpCond flagDest flagCond : U256}
    (loadSlot : ∃ address, load.start.state.stack[0]? = some address ∧ address.toNat = 0x120)
    (maskRun : NextTrace (maskGuardOps maskDest sm) load jump)
    (flagRun : NextTrace (flagGuardOps flagWord destWord sf sd) firstFlag flagJump)
    (guardStack : jump.start.state.stack = jumpDest :: jumpCond :: firstFlag.start.state.stack)
    (guardMem : firstFlag.start.state.memory = jump.start.state.memory)
    (flagStack : flagJump.start.state.stack = flagDest :: flagCond :: header.start.state.stack)
    (headerMem : header.start.state.memory = flagJump.start.state.memory) :
    ∃ target rest, header.start.state.stack = target :: rest ∧
      target = (header.start.state.memory.wordAt 0x120).and keyMask := by
  obtain ⟨address, atTop, addressNat⟩ := loadSlot
  obtain ⟨rest, loadStack⟩ : ∃ rest, load.start.state.stack = address :: rest := by
    generalize h : load.start.state.stack = stack at atTop
    cases stack with
    | nil => simp only [List.getElem?_nil, reduceCtorEq] at atTop
    | cons actual rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atTop
      subst actual
      exact ⟨rest, rfl⟩
  obtain ⟨_, _, atGuard, keepLoad⟩ := maskGuard_effect maskRun loadStack
  have exactFlagInputs := (List.cons.inj (List.cons.inj (guardStack.symm.trans atGuard)).2).2
  obtain ⟨_, _, afterFlag, keepFlag⟩ := flagGuard_effect flagRun exactFlagInputs
  have headerStack := (List.cons.inj (List.cons.inj (flagStack.symm.trans afterFlag)).2).2
  refine ⟨_, rest, headerStack, ?_⟩
  have keep : header.start.state.memory.ByteEq load.start.state.memory := by
    rw [headerMem]
    apply Memory.byteEq_trans keepFlag
    rw [guardMem]
    exact keepLoad
  rw [addressNat, Memory.wordAt_eq_of_byteEq keep]

private theorem init_next_mem {src dst : Frame.Run.Node} (hn : src.parentNext = some dst) :
    dst ∈ Frame.Run.spine src.run := by
  rw [spine_of_parentNext_some hn]
  exact List.mem_cons_of_mem _ (spine_self_mem dst)

private def beforeInitGuardLoad : List (Nat × NextOp) :=
  [
    (0x10a4, .plain .mload),
    (0x10a5, .push (List.replicate 20 0xff) (by decide)),
    (0x10ba, .plain (.dup 1)),
    (0x10bb, .plain .and),
    (0x10bc, .plain (.swap 0)),
    (0x10bd, .plain (.dup 1)),
    (0x10be, .plain .caller),
    (0x10bf, .plain .sub),
    (0x10c0, .push [0x12, 0xe0] (by decide))
  ]

private def beforeInitGuardFlag : List (Nat × NextOp) :=
  [
    (0x12e1, .push [0x20, 0x00] (by decide)),
    (0x12e4, .plain .and),
    (0x12e5, .push [0x12, 0xef] (by decide))
  ]

private def beforeInitLoadTable : List (Nat × Nat) := hookTraceTable 0x10c3 beforeInitGuardLoad

private def beforeInitFlagTable : List (Nat × Nat) :=
  (0x12e1, 0x12e0) :: hookTraceTable 0x12e8 beforeInitGuardFlag

private theorem beforeInitLoadTable_ok :
    startsAllAt (hookTracePredWindowOk 0x10a4 0x10c3 beforeInitLoadTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem beforeInitFlagTable_ok :
    startsAllAt (hookTracePredWindowOk 0x12e1 0x12e8 beforeInitFlagTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem beforeInitGuardLoad_ok :
    nextTraceOk decT (hookTracePredWindow 0x10a4 0x10c3 beforeInitLoadTable)
      0x10c3 beforeInitGuardLoad = true := by decide +kernel

private theorem beforeInitGuardFlag_ok :
    nextTraceOk decT (hookTracePredWindow 0x12e1 0x12e8 beforeInitFlagTable)
      0x12e8 beforeInitGuardFlag = true := by decide +kernel

/-- The beforeInit callback target is the masked word loaded from the key. -/
theorem beforeInit_target_fromHeader {F header entry : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hh : header ∈ Frame.Run.spine F.run) (hpHead : header.start.pc = 0x12ef)
    (hreach : entry ∈ Frame.Run.spine header.run) (hpEntry : entry.start.pc = 0x3f25)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∃ target rest, header.start.state.stack = target :: rest ∧
      target = (header.start.state.memory.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)) := by
  obtain ⟨flagJump, hfj, flagNext, hpFlagJump, fd, fw, fbase, flagStack, _, _, hs, hm⟩ :=
    jumpIn_12ef_pred hcode hpc hh hpHead
  obtain ⟨flag, hf, hpFlag, flagRun⟩ :=
    hookNextTrace_back_window hcode hpc hfj hpFlagJump beforeInitFlagTable_ok beforeInitGuardFlag_ok
  change flag.start.pc = 0x12e1 at hpFlag
  obtain ⟨guard, hg, ng, hpGuard⟩ := hookTrace_back_window beforeInitFlagTable_ok hcode hpc hf hpFlag
    (p := 0x12e0) (by decide +kernel)
  obtain ⟨jump, hj, nj, hpJump⟩ := initHook_guard_origin
    (jumpPc := 0x10c3) (by left; rfl) hcode hpc hg hpGuard
  obtain ⟨_, _, gs, gm⟩ := initGuard_inputs hcode hj hpJump hg hpGuard
    (by decide +kernel) (by decide +kernel) nj ng
  obtain ⟨load, hl, hpLoad, loadRun⟩ :=
    hookNextTrace_back_window hcode hpc hj hpJump beforeInitLoadTable_ok beforeInitGuardLoad_ok
  change load.start.pc = 0x10a4 at hpLoad
  have fromLoad : entry ∈ Frame.Run.spine load.run :=
    spine_mem_spine_trans loadRun.end_mem
      (spine_mem_spine_trans (init_next_mem nj)
        (spine_mem_spine_trans (init_next_mem ng)
          (spine_mem_spine_trans flagRun.end_mem
            (spine_mem_spine_trans (init_next_mem flagNext) hreach))))
  have watch := memWatch_of_reachesHook hcode hpc hpot hl ⟨entry, fromLoad, hpEntry⟩
  have loadSlot := memWatch_const_at watch (idx := 0) (c := 0x120) fun ptr st checked => by
    rw [hpLoad] at checked
    simp only [watchPcOk, if_neg (by decide : ¬ (0x10a4 : Nat) < 0x0623), Bool.and_eq_true] at checked
    exact checked.2
  have flagArgs : flagJump.start.state.stack = fd :: fw :: header.start.state.stack := by
    rw [flagStack, hs]
  exact initTarget_from_guards (maskDest := [0x12, 0xe0])
    (flagWord := [0x20, 0x00]) (destWord := [0x12, 0xef])
    (sm := by decide) (sf := by decide) (sd := by decide)
    loadSlot loadRun flagRun gs gm flagArgs hm

private def afterInitGuardLoad : List (Nat × NextOp) :=
  [
    (0x11ca, .plain .mload),
    (0x11cb, .push (List.replicate 20 0xff) (by decide)),
    (0x11e0, .plain (.dup 1)),
    (0x11e1, .plain .and),
    (0x11e2, .plain (.swap 0)),
    (0x11e3, .plain (.dup 1)),
    (0x11e4, .plain .caller),
    (0x11e5, .plain .sub),
    (0x11e6, .push [0x11, 0xf4] (by decide))
  ]

private def afterInitGuardFlag : List (Nat × NextOp) :=
  [
    (0x11f5, .push [0x10, 0x00] (by decide)),
    (0x11f8, .plain .and),
    (0x11f9, .push [0x12, 0x03] (by decide))
  ]

private def afterInitLoadTable : List (Nat × Nat) := hookTraceTable 0x11e9 afterInitGuardLoad

private def afterInitFlagTable : List (Nat × Nat) :=
  (0x11f5, 0x11f4) :: hookTraceTable 0x11fc afterInitGuardFlag

private theorem afterInitLoadTable_ok :
    startsAllAt (hookTracePredWindowOk 0x11ca 0x11e9 afterInitLoadTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem afterInitFlagTable_ok :
    startsAllAt (hookTracePredWindowOk 0x11f5 0x11fc afterInitFlagTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem afterInitGuardLoad_ok :
    nextTraceOk decT (hookTracePredWindow 0x11ca 0x11e9 afterInitLoadTable)
      0x11e9 afterInitGuardLoad = true := by decide +kernel

private theorem afterInitGuardFlag_ok :
    nextTraceOk decT (hookTracePredWindow 0x11f5 0x11fc afterInitFlagTable)
      0x11fc afterInitGuardFlag = true := by decide +kernel

/-- The afterInit callback target is the masked word loaded from the key. -/
theorem afterInit_target_fromHeader {F header entry : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hh : header ∈ Frame.Run.spine F.run) (hpHead : header.start.pc = 0x1203)
    (hreach : entry ∈ Frame.Run.spine header.run) (hpEntry : entry.start.pc = 0x3f25)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∃ target rest, header.start.state.stack = target :: rest ∧
      target = (header.start.state.memory.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)) := by
  obtain ⟨flagJump, hfj, flagNext, hpFlagJump, fd, fw, fbase, flagStack, _, _, hs, hm⟩ :=
    jumpIn_1203_pred hcode hpc hh hpHead
  obtain ⟨flag, hf, hpFlag, flagRun⟩ :=
    hookNextTrace_back_window hcode hpc hfj hpFlagJump afterInitFlagTable_ok afterInitGuardFlag_ok
  change flag.start.pc = 0x11f5 at hpFlag
  obtain ⟨guard, hg, ng, hpGuard⟩ := hookTrace_back_window afterInitFlagTable_ok hcode hpc hf hpFlag
    (p := 0x11f4) (by decide +kernel)
  obtain ⟨jump, hj, nj, hpJump⟩ := initHook_guard_origin
    (jumpPc := 0x11e9) (by right; rfl) hcode hpc hg hpGuard
  obtain ⟨_, _, gs, gm⟩ := initGuard_inputs hcode hj hpJump hg hpGuard
    (by decide +kernel) (by decide +kernel) nj ng
  obtain ⟨load, hl, hpLoad, loadRun⟩ :=
    hookNextTrace_back_window hcode hpc hj hpJump afterInitLoadTable_ok afterInitGuardLoad_ok
  change load.start.pc = 0x11ca at hpLoad
  have fromLoad : entry ∈ Frame.Run.spine load.run :=
    spine_mem_spine_trans loadRun.end_mem
      (spine_mem_spine_trans (init_next_mem nj)
        (spine_mem_spine_trans (init_next_mem ng)
          (spine_mem_spine_trans flagRun.end_mem
            (spine_mem_spine_trans (init_next_mem flagNext) hreach))))
  have watch := memWatch_of_reachesHook hcode hpc hpot hl ⟨entry, fromLoad, hpEntry⟩
  have loadSlot := memWatch_const_at watch (idx := 0) (c := 0x120) fun ptr st checked => by
    rw [hpLoad] at checked
    simp only [watchPcOk, if_neg (by decide : ¬ (0x11ca : Nat) < 0x0623), Bool.and_eq_true] at checked
    exact checked.2
  have flagArgs : flagJump.start.state.stack = fd :: fw :: header.start.state.stack := by
    rw [flagStack, hs]
  exact initTarget_from_guards (maskDest := [0x11, 0xf4])
    (flagWord := [0x10, 0x00]) (destWord := [0x12, 0x03])
    (sm := by decide) (sf := by decide) (sd := by decide)
    loadSlot loadRun flagRun gs gm flagArgs hm

end Blanc.Lift.UniswapV4.PoolManager
