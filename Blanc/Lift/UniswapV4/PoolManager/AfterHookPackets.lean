import Blanc.Lift.ShuffleInputs
import Blanc.Lift.UniswapV4.PoolManager.AfterHookChecks
import Blanc.Lift.UniswapV4.PoolManager.HookAllocation
import Blanc.Lift.UniswapV4.PoolManager.HookPacketFinalizer
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRuns
import Blanc.Lift.UniswapV4.PoolManager.HookOriginIn
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers

/-! # Hook packets entering through the return-delta helper -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def afterHookResumeOps (bit : UInt8) : List NextOp :=
  [.push [bit] (by simp only [List.length_cons, List.length_nil]; omega), .plain (.dup 2), .plain .and, .plain .iszero,
   .plain .iszero, .plain (.swap 1), .push [0x45, 0x9f] (by decide)]

private def afterHookResumeRun (bit : UInt8) : SFunc :=
  .dest ((afterHookResumeOps bit).foldr SFunc.next .ret)

private def afterHookDeltaOps : List NextOp :=
  [.plain (.swap 0), .push [0x45, 0xa9] (by decide), .plain (.swap 1),
   .push [0x3f, 0x25] (by decide)]

private def afterHookDeltaRun : SFunc := .dest (afterHookDeltaOps.foldr SFunc.next .ret)

def afterHookAllocatorContinuations : List Nat := [0x391b, 0x39a0, 0x3efc]

private def afterAddHookPath : List (Nat × NextOp) :=
  [
    (0x391c, .push [0x02] (by decide)),
    (0x391e, .plain (.dup 2)),
    (0x391f, .plain .and),
    (0x3920, .plain .iszero),
    (0x3921, .plain .iszero),
    (0x3922, .plain (.swap 1)),
    (0x3923, .push [0x45, 0x9f] (by decide))
  ]

private def afterAddHookTable : List (Nat × Nat) :=
  (0x391c, 0x391b) :: hookTraceTable 0x3926 afterAddHookPath

private theorem afterAddHookTable_ok :
    startsAllAt (hookTracePredWindowOk 0x391c 0x3926 afterAddHookTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem afterAddHookPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x391c 0x3926 afterAddHookTable) 0x3926 afterAddHookPath = true := by
  decide +kernel

private theorem afterAddHook_trace {F jump dst : Frame.Run.Node} {dest : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hj : jump ∈ Frame.Run.spine F.run) (hp : jump.start.pc = 0x3926)
    (next : jump.parentNext = some dst) (stack : jump.start.state.stack = dest :: rest) :
    ∃ start ∈ Frame.Run.spine F.run, start.start.pc = 0x391b ∧
      SFunc.RunSpine cert start (afterHookResumeRun 2) (some dst) ∧ dst ∈ Frame.Run.spine start.run := by
  obtain ⟨start, hs, hpStart, run, reaches, _⟩ := hookTrace_dest_jumpSpine (startPc := 0x391b)
    afterAddHookTable_ok afterAddHookPath_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hcode hpc hj hp next stack
  exact ⟨start, hs, hpStart, run, reaches⟩

private def afterRemoveHookPath : List (Nat × NextOp) :=
  [
    (0x39a1, .push [0x01] (by decide)),
    (0x39a3, .plain (.dup 2)),
    (0x39a4, .plain .and),
    (0x39a5, .plain .iszero),
    (0x39a6, .plain .iszero),
    (0x39a7, .plain (.swap 1)),
    (0x39a8, .push [0x45, 0x9f] (by decide))
  ]

private def afterRemoveHookTable : List (Nat × Nat) :=
  (0x39a1, 0x39a0) :: hookTraceTable 0x39ab afterRemoveHookPath

private theorem afterRemoveHookTable_ok :
    startsAllAt (hookTracePredWindowOk 0x39a1 0x39ab afterRemoveHookTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem afterRemoveHookPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x39a1 0x39ab afterRemoveHookTable) 0x39ab afterRemoveHookPath = true := by
  decide +kernel

private theorem afterRemoveHook_trace {F jump dst : Frame.Run.Node} {dest : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hj : jump ∈ Frame.Run.spine F.run) (hp : jump.start.pc = 0x39ab)
    (next : jump.parentNext = some dst) (stack : jump.start.state.stack = dest :: rest) :
    ∃ start ∈ Frame.Run.spine F.run, start.start.pc = 0x39a0 ∧
      SFunc.RunSpine cert start (afterHookResumeRun 1) (some dst) ∧ dst ∈ Frame.Run.spine start.run := by
  obtain ⟨start, hs, hpStart, run, reaches, _⟩ := hookTrace_dest_jumpSpine (startPc := 0x39a0)
    afterRemoveHookTable_ok afterRemoveHookPath_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hcode hpc hj hp next stack
  exact ⟨start, hs, hpStart, run, reaches⟩

private def afterSwapHookPath : List (Nat × NextOp) :=
  [
    (0x3efd, .push [0x04] (by decide)),
    (0x3eff, .plain (.dup 2)),
    (0x3f00, .plain .and),
    (0x3f01, .plain .iszero),
    (0x3f02, .plain .iszero),
    (0x3f03, .plain (.swap 1)),
    (0x3f04, .push [0x45, 0x9f] (by decide))
  ]

private def afterSwapHookTable : List (Nat × Nat) :=
  (0x3efd, 0x3efc) :: hookTraceTable 0x3f07 afterSwapHookPath

private theorem afterSwapHookTable_ok :
    startsAllAt (hookTracePredWindowOk 0x3efd 0x3f07 afterSwapHookTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem afterSwapHookPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x3efd 0x3f07 afterSwapHookTable) 0x3f07 afterSwapHookPath = true := by
  decide +kernel

private theorem afterSwapHook_trace {F jump dst : Frame.Run.Node} {dest : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hj : jump ∈ Frame.Run.spine F.run) (hp : jump.start.pc = 0x3f07)
    (next : jump.parentNext = some dst) (stack : jump.start.state.stack = dest :: rest) :
    ∃ start ∈ Frame.Run.spine F.run, start.start.pc = 0x3efc ∧
      SFunc.RunSpine cert start (afterHookResumeRun 4) (some dst) ∧ dst ∈ Frame.Run.spine start.run := by
  obtain ⟨start, hs, hpStart, run, reaches, _⟩ := hookTrace_dest_jumpSpine (startPc := 0x3efc)
    afterSwapHookTable_ok afterSwapHookPath_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hcode hpc hj hp next stack
  exact ⟨start, hs, hpStart, run, reaches⟩

private def afterHookDeltaPath : List (Nat × NextOp) :=
  [
    (0x45a0, .plain (.swap 0)),
    (0x45a1, .push [0x45, 0xa9] (by decide)),
    (0x45a4, .plain (.swap 1)),
    (0x45a5, .push [0x3f, 0x25] (by decide))
  ]

private def afterHookDeltaTable : List (Nat × Nat) :=
  (0x45a0, 0x459f) :: hookTraceTable 0x45a8 afterHookDeltaPath

private theorem afterHookDeltaTable_ok :
    startsAllAt (hookTracePredWindowOk 0x45a0 0x45a8 afterHookDeltaTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem afterHookDeltaPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x45a0 0x45a8 afterHookDeltaTable) 0x45a8 afterHookDeltaPath = true := by
  decide +kernel

private theorem afterHookDelta_trace {F jump dst : Frame.Run.Node} {dest : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hj : jump ∈ Frame.Run.spine F.run) (hp : jump.start.pc = 0x45a8)
    (next : jump.parentNext = some dst) (stack : jump.start.state.stack = dest :: rest) :
    ∃ start ∈ Frame.Run.spine F.run, start.start.pc = 0x459f ∧
      SFunc.RunSpine cert start (afterHookDeltaRun) (some dst) ∧ dst ∈ Frame.Run.spine start.run := by
  obtain ⟨start, hs, hpStart, run, reaches, _⟩ := hookTrace_dest_jumpSpine (startPc := 0x459f)
    afterHookDeltaTable_ok afterHookDeltaPath_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hcode hpc hj hp next stack
  exact ⟨start, hs, hpStart, run, reaches⟩


private theorem afterHookDelta_effect {first last : Frame.Run.Node}
    {target data : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert first afterHookDeltaRun (some last))
    (hst : first.start.state.stack = target :: data :: rest) :
    last.start.state.stack = target :: data :: Bytes.toU256 [0x45, 0xa9] :: rest ∧
    last.start.state.memory.ByteEq first.start.state.memory := by
  have hc : first.start.context = first.start.context := rfl
  have hm := Memory.ByteEq.refl first.start.state.memory
  have result : SpineSeg (fun _ => True) (fun node =>
      node.start.state.stack = target :: data :: Bytes.toU256 [0x45, 0xa9] :: rest ∧
      node.start.state.memory.ByteEq first.start.state.memory) first (some last) := by
    simp only [afterHookDeltaRun, afterHookDeltaOps, List.foldr_cons, List.foldr_nil] at hs
    step_cps_all
    apply cps_ret hs hst hm
    intro _ _ _ stack memory
    exact ⟨stack, memory⟩
  exact result.2 last rfl

private theorem afterHookResume_inputs {first last : Frame.Run.Node} {bit : UInt8}
    (hs : SFunc.RunSpine cert first (afterHookResumeRun bit) (some last)) :
    ∃ data target rest, first.start.state.stack = data :: target :: rest := by
  simp only [afterHookResumeRun, afterHookResumeOps, List.foldr_cons, List.foldr_nil] at hs
  cases hs with
  | dest _ _ burn body =>
    cases body with
    | next _ push _ _ body =>
      cases body with
      | next _ dup _ _ _ =>
        obtain ⟨target, read⟩ := step_dup_input dup
        rw [(step_push push).1, burn.stack_eq] at read
        change first.start.state.stack[1]? = some target at read
        generalize hs : first.start.state.stack = words at read
        rcases words with _ | ⟨data, _ | ⟨word, rest⟩⟩ <;>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil,
            Option.some.injEq, reduceCtorEq] at read
        subst word
        exact ⟨data, target, rest, rfl⟩

private theorem afterHookResume_effect {first last : Frame.Run.Node} {bit : UInt8}
    {data target : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert first (afterHookResumeRun bit) (some last))
    (hst : first.start.state.stack = data :: target :: rest) :
    ∃ flag, last.start.state.stack = target :: data :: flag :: rest ∧
      last.start.state.memory.ByteEq first.start.state.memory := by
  have hc : first.start.context = first.start.context := rfl
  have hm := Memory.ByteEq.refl first.start.state.memory
  have result : SpineSeg (fun _ => True) (fun node =>
      ∃ flag, node.start.state.stack = target :: data :: flag :: rest ∧
        node.start.state.memory.ByteEq first.start.state.memory) first (some last) := by
    simp only [afterHookResumeRun, afterHookResumeOps, List.foldr_cons, List.foldr_nil] at hs
    step_cps_all
    apply cps_ret hs hst hm
    intro _ _ _ stack memory
    exact ⟨_, stack, memory⟩
  exact result.2 last rfl

private theorem afterHook_resume_fromDelta {F delta : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hd : delta ∈ Frame.Run.spine F.run) (hp : delta.start.pc = 0x459f) :
    ∃ start ∈ Frame.Run.spine F.run, start.start.pc ∈ afterHookAllocatorContinuations ∧
      ∃ bit, SFunc.RunSpine cert start (afterHookResumeRun bit) (some delta) ∧
        delta ∈ Frame.Run.spine start.run := by
  obtain ⟨jump, hj, hn, site, dest, rest, stack, _, _, _⟩ := jumpIn_459f_pred hcode hpc hd hp
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at site
  rcases site with afterSwap | afterAdd | afterRemove
  · obtain ⟨src, hs, hpcSrc, run, reached⟩ := afterSwapHook_trace hcode hpc hj afterSwap hn stack
    exact ⟨src, hs, by rw [hpcSrc]; decide, 4, run, reached⟩
  · obtain ⟨src, hs, hpcSrc, run, reached⟩ := afterAddHook_trace hcode hpc hj afterAdd hn stack
    exact ⟨src, hs, by rw [hpcSrc]; decide, 2, run, reached⟩
  · obtain ⟨src, hs, hpcSrc, run, reached⟩ := afterRemoveHook_trace hcode hpc hj afterRemove hn stack
    exact ⟨src, hs, by rw [hpcSrc]; decide, 1, run, reached⟩

/-- The return-delta wrapper preserves the allocator's packet and passes its
original target to the shared helper. -/
theorem afterHook_fromAllocatorReturn {F caller entry : Frame.Run.Node} {dest : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hc : caller ∈ Frame.Run.spine F.run) (hp : caller.start.pc = 0x45a8)
    (hn : caller.parentNext = some entry) (stack : caller.start.state.stack = dest :: rest) :
    ∃ resume ∈ Frame.Run.spine F.run, resume.start.pc ∈ afterHookAllocatorContinuations ∧
      ∃ data target flag tail, resume.start.state.stack = data :: target :: tail ∧
        entry.start.state.stack = target :: data :: Bytes.toU256 [0x45, 0xa9] :: flag :: tail ∧
        entry.start.state.memory.ByteEq resume.start.state.memory ∧
        entry ∈ Frame.Run.spine resume.run := by
  obtain ⟨delta, hd, hpDelta, deltaRun, reaches⟩ := afterHookDelta_trace hcode hpc hc hp hn stack
  obtain ⟨resume, hr, hpResume, bit, resumeRun, deltaReach⟩ :=
    afterHook_resume_fromDelta hcode hpc hd hpDelta
  obtain ⟨data, target, tail, resumeStack⟩ := afterHookResume_inputs resumeRun
  obtain ⟨flag, deltaStack, deltaMem⟩ := afterHookResume_effect resumeRun resumeStack
  obtain ⟨entryStack, entryMem⟩ := afterHookDelta_effect deltaRun deltaStack
  exact ⟨resume, hr, hpResume, data, target, flag, tail, resumeStack, entryStack,
    Memory.byteEq_trans entryMem deltaMem, spine_mem_spine_trans deltaReach reaches⟩


private theorem afterHookAllocator_closed {p : Nat} (hp : p ∈ afterHookAllocatorContinuations) :
    CallOriginClosed cert p [(0x391a, 138)] allEntries := by
  simp only [afterHookAllocatorContinuations, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact afterAddAllocator_closed
  · exact afterRemoveAllocator_closed
  · exact afterSwapAllocator_closed

/-- Recover the same packet length and free-pointer writes for the three
return-delta continuations. -/
theorem afterHook_packet_fromFinalizer {F caller entry : Frame.Run.Node} {jumpDest : U256} {stackRest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hc : caller ∈ Frame.Run.spine F.run) (hp : caller.start.pc = 0x45a8)
    (hn : caller.parentNext = some entry) (stack : caller.start.state.stack = jumpDest :: stackRest)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∃ origin ∈ Frame.Run.spine F.run, origin.start.pc = 0x38ef ∧
      ∃ (endPtr startPtr allocRet data target flag newPtr : U256) (tail : List U256),
        origin.start.state.stack = endPtr :: startPtr :: allocRet :: data :: target :: tail ∧
        allocRet.toNat ∈ afterHookAllocatorContinuations ∧
        entry.start.state.stack = target :: data :: Bytes.toU256 [0x45, 0xa9] :: flag :: tail ∧
        data.toNat + 32 < 2 ^ 63 ∧
        entry.start.state.memory.ByteEq ((origin.start.state.memory.write data.toNat
          ((endPtr - startPtr) + Nat.toU256 (2 ^ 256 - 32)).toBytes).write 64 newPtr.toBytes) ∧
        entry ∈ Frame.Run.spine origin.run := by
  obtain ⟨resume, hr, hpResume, data, target, flag, tail, resumeStack, entryStack, entryMem, entryReach⟩ :=
    afterHook_fromAllocatorReturn hcode hpc hc hp hn stack
  obtain ⟨alloc, ha, site, ptr, size, ret, d, rest, allocStack, retPc, keptStack, newPtr,
    allocMem, _, _, allocReach⟩ :=
    hookAllocator_of_return (afterHookAllocator_closed hpResume)
      (fun _ h => (Prod.mk.inj (List.mem_singleton.mp h)).2) hcode hpc hr rfl
  have allocPc := (Prod.mk.inj (List.mem_singleton.mp site)).1
  obtain ⟨origin, ho, hpOrigin, endPtr, startPtr, saved, base, suffix, originStack, calleeStack, bytes,
    baseBound, firstReach⟩ := packetFinalizer_beforeAllocator hcode hpc ha allocPc hpot
  have passed := keptStack.symm.trans resumeStack
  have aligned := calleeStack.symm.trans allocStack
  rw [passed] at aligned
  simp only [List.cons.injEq] at aligned
  obtain ⟨_, _, _, hret, hbase, htail⟩ := aligned
  rw [hret, hbase, htail] at originStack
  rw [hbase] at bytes baseBound
  refine ⟨origin, ho, hpOrigin, endPtr, startPtr, ret, data, target, flag, newPtr, tail,
    originStack, by rw [retPc]; exact hpResume, entryStack, baseBound, ?_,
    spine_mem_spine_trans firstReach (spine_mem_spine_trans allocReach entryReach)⟩
  rw [← bytes]
  exact Memory.byteEq_trans entryMem allocMem

end Blanc.Lift.UniswapV4.PoolManager
