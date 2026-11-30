import Blanc.Lift.WordInputs
import Blanc.Lift.UniswapV4.PoolManager.HookFreePtr
import Blanc.Lift.UniswapV4.PoolManager.HookPacketOrigin
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers

/-! # The beforeSwap callback packet

Recover the packet allocation and its inputs from the deployed manager's frame spine.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem beforeSwapAllocator_return_closed :
    CallOriginClosed cert 0x3c60 [(0x391a, 138)] allEntries := by
  refine callOriginClosed_of_batches _ allEntries_batches ?_
  intro batch member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide +kernel

/-- The beforeSwap continuation follows the exact packet-allocator run, which
writes only the new free pointer and preserves the caller's remaining stack. -/
theorem beforeSwap_allocator_packet {F x : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x3c60) :
    ∃ call ∈ Frame.Run.spine F.run, call.start.pc = 0x391a ∧
      ∃ (ptr size ret dest : U256) (rest : List U256),
        call.start.state.stack = dest :: ptr :: size :: ret :: rest ∧
        ret.toNat = 0x3c60 ∧ x.start.state.stack = rest ∧
        ∃ newPtr : U256, x.start.state.memory.ByteEq (call.start.state.memory.write 64 newPtr.toBytes) ∧
          ptr.toNat ≤ newPtr.toNat ∧ newPtr.toNat < 2 ^ 64 := by
  obtain ⟨call, hcall, k, sub, g, hsite, _, hg, hrun,
    ⟨e, dest, he, _, _, _, hpop, ret, words, base, hret, hstack, hmatch⟩, _⟩ :=
      spine_callNext_origin_callee cert_check beforeSwapAllocator_return_closed (by decide) hcode hpc hx hxp
  obtain ⟨hcallPc, hk⟩ := Prod.mk.inj (List.mem_singleton.mp hsite)
  subst k
  rw [show cert.prog[138]? = some t_2e2e_c138 from rfl, Option.some.injEq] at hg
  subst g
  let e138 : Entry := ⟨0x2e2e, [.unk, .unk, .ret], 0⟩
  have he138 : cert.entries[138]? = some e138 := rfl
  rw [he138, Option.some.injEq] at he
  subst e
  change FrameMatches ret [.unk, .unk, .ret] words at hmatch
  have hlength : words.length = 3 := hmatch.length.symm
  rcases words with _ | ⟨ptr, _ | ⟨size, _ | ⟨saved, _ | _⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlength <;> try omega
  obtain ⟨word, hword, hin⟩ := forall₂_getElem? hmatch
    (by rfl : ([.unk, .unk, .ret] : List AVal)[2]? = some .ret)
  have hsaved : saved = ret := (Option.some.inj (show some saved = some word from hword)).trans hin
  subst saved
  have heffect := (c138_spec (P := fun _ => True) hrun rfl hstack
    (Memory.ByteEq.refl sub.start.state.memory)).2 x rfl
  obtain ⟨hxStack, hxMem, hlow, hhigh⟩ := heffect
  have hcallStack := hpop.stack_eq
  rw [hstack] at hcallStack
  refine ⟨call, hcall, hcallPc, ptr, size, ret, dest, base, hcallStack,
    hret.symm.trans hxp, hxStack, _, ?_, hlow, hhigh⟩
  rw [← hpop.memory_eq]
  exact hxMem

private def packetFinalizerPreds : List (Nat × Nat) :=
  [(0x391a, 0x3917), (0x3917, 0x3916), (0x3916, 0x3915), (0x3915, 0x3914),
   (0x3914, 0x3913), (0x3913, 0x3912), (0x3912, 0x38f1), (0x38f1, 0x38f0),
   (0x38f0, 0x38ef)]

private theorem packetFinalizerPreds_ok :
    startsAllAt (predOkT packetFinalizerPreds) 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem packetFinalizerPreds_noJump :
    packetFinalizerPreds.all (fun p => !(jumpable code p.1)) = true := by decide +kernel

private theorem packetFinalizer_back {F x : Frame.Run.Node} {p q : Nat}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hq : x.start.pc = q) (hnz : q ≠ 0)
    (hlookup : packetFinalizerPreds.lookup q = some p) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = p ∧
      y.start.context.code = Blanc.V4.managerCode := by
  obtain ⟨before, after, splitPreds, _⟩ := List.lookup_eq_some_iff.mp hlookup
  have hmem : (q, p) ∈ packetFinalizerPreds := by
    rw [splitPreds]
    exact List.mem_append.mpr (.inr (List.mem_cons_self ..))
  have hno : jumpable code q = false := by
    simpa only [Bool.not_eq_true'] using List.all_eq_true.mp packetFinalizerPreds_noJump _ hmem
  exact spine_backT packetFinalizerPreds_ok hcode hpc hx hq hnz ⟨hlookup, hno⟩

private def finalizerMask : Bytes := List.replicate 31 0xff ++ [0xe0]

private theorem packetFinalizer_decode :
    jumpAtD decT 0x38ef .jumpdest = true ∧
    nextAtD decT 0x38f0 (.plain .sub) = true ∧
    nextAtD decT 0x38f1 (.push finalizerMask (by decide)) = true ∧
    nextAtD decT 0x3912 (.plain (.dup 1)) = true ∧
    nextAtD decT 0x3913 (.plain .add) = true ∧
    nextAtD decT 0x3914 (.plain (.dup 3)) = true ∧
    nextAtD decT 0x3915 (.plain .mstore) = true ∧
    nextAtD decT 0x3916 (.plain (.dup 2)) = true ∧
    nextAtD decT 0x3917 (.push [0x2e, 0x2e] (by decide)) = true := by decide +kernel

private structure PacketFinalizerTrace (origin call : Frame.Run.Node) where
  nSub : Frame.Run.Node
  nMask : Frame.Run.Node
  n12 : Frame.Run.Node
  n13 : Frame.Run.Node
  n14 : Frame.Run.Node
  n15 : Frame.Run.Node
  n16 : Frame.Run.Node
  n17 : Frame.Run.Node
  entryStack : nSub.start.state.stack = origin.start.state.stack
  entryMemory : nSub.start.state.memory = origin.start.state.memory
  subtract : NextOp.Run nSub.start.context nSub.start.state (.plain .sub) nMask.start.state
  pushMask : NextOp.Run nMask.start.context nMask.start.state (.push finalizerMask (by decide)) n12.start.state
  dupRaw : NextOp.Run n12.start.context n12.start.state (.plain (.dup 1)) n13.start.state
  addMask : NextOp.Run n13.start.context n13.start.state (.plain .add) n14.start.state
  dupData : NextOp.Run n14.start.context n14.start.state (.plain (.dup 3)) n15.start.state
  storeLength : NextOp.Run n15.start.context n15.start.state (.plain .mstore) n16.start.state
  dupAlloc : NextOp.Run n16.start.context n16.start.state (.plain (.dup 2)) n17.start.state
  pushAlloc : NextOp.Run n17.start.context n17.start.state (.push [0x2e, 0x2e] (by decide)) call.start.state
  potential : Machine.memoryPotential n16.start.state.machine < 2 ^ 63

private theorem packetFinalizer_trace {F call : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hcall : call ∈ Frame.Run.spine F.run) (hcallPc : call.start.pc = 0x391a)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∃ origin ∈ Frame.Run.spine F.run, origin.start.pc = 0x38ef ∧ Nonempty (PacketFinalizerTrace origin call) := by
  have manager : F.start.context.code = Blanc.V4.managerCode := hcode.trans code_eq_managerCode
  obtain ⟨n17, m17, e17, p17, c17⟩ := packetFinalizer_back manager hpc hcall hcallPc
    (by decide) (p := 0x3917) (by decide)
  obtain ⟨n16, m16, e16, p16, c16⟩ := packetFinalizer_back manager hpc m17 p17
    (by decide) (p := 0x3916) (by decide)
  obtain ⟨n15, m15, e15, p15, c15⟩ := packetFinalizer_back manager hpc m16 p16
    (by decide) (p := 0x3915) (by decide)
  obtain ⟨n14, m14, e14, p14, c14⟩ := packetFinalizer_back manager hpc m15 p15
    (by decide) (p := 0x3914) (by decide)
  obtain ⟨n13, m13, e13, p13, c13⟩ := packetFinalizer_back manager hpc m14 p14
    (by decide) (p := 0x3913) (by decide)
  obtain ⟨n12, m12, e12, p12, c12⟩ := packetFinalizer_back manager hpc m13 p13
    (by decide) (p := 0x3912) (by decide)
  obtain ⟨nMask, mMask, eMask, pMask, cMask⟩ := packetFinalizer_back manager hpc m12 p12
    (by decide) (p := 0x38f1) (by decide)
  obtain ⟨nSub, mSub, eSub, pSub, cSub⟩ := packetFinalizer_back manager hpc mMask pMask
    (by decide) (p := 0x38f0) (by decide)
  obtain ⟨origin, hOrigin, eDest, pDest, cDest⟩ := packetFinalizer_back manager hpc mSub pSub
    (by decide) (p := 0x38ef) (by decide)
  obtain ⟨hopDest, hopSub, hopMask, hopDupRaw, hopAdd, hopData, hopStore, hopAlloc, hopPush⟩ :=
    packetFinalizer_decode
  have opDest : origin.start.context.code.getOp origin.start.pc = some (.jump .jumpdest) := by
    rw [cDest, pDest, ← code_eq_managerCode]
    exact op_jump hopDest
  obtain ⟨_, destRun, _, destState⟩ := parentNext_jumpOp opDest eDest
  have destEffect := (jumpdest_run destRun).2.2
  have hentryStack : nSub.start.state.stack = origin.start.state.stack := by
    rw [← destState]
    exact destEffect.stack_eq
  have hentryMemory : nSub.start.state.memory = origin.start.state.memory := by
    rw [← destState]
    exact destEffect.memory_eq
  refine ⟨origin, hOrigin, pDest, ⟨⟨nSub, nMask, n12, n13, n14, n15, n16, n17, hentryStack,
    hentryMemory, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpot n16 m16⟩⟩⟩
  · exact run_of_parentNext eSub cSub (by rw [pSub]; exact hopSub)
  · exact run_of_parentNext eMask cMask (by rw [pMask]; exact hopMask)
  · exact run_of_parentNext e12 c12 (by rw [p12]; exact hopDupRaw)
  · exact run_of_parentNext e13 c13 (by rw [p13]; exact hopAdd)
  · exact run_of_parentNext e14 c14 (by rw [p14]; exact hopData)
  · exact run_of_parentNext e15 c15 (by rw [p15]; exact hopStore)
  · exact run_of_parentNext e16 c16 (by rw [p16]; exact hopAlloc)
  · exact run_of_parentNext e17 c17 (by rw [p17]; exact hopPush)

/-- The packet finalizer subtracts the beginning from the end pointer, stores the
ABI packet length, and forwards the raw extent to the allocator. -/
theorem packetFinalizer_beforeAllocator {F call : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hcall : call ∈ Frame.Run.spine F.run) (hcallPc : call.start.pc = 0x391a)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∃ origin ∈ Frame.Run.spine F.run, origin.start.pc = 0x38ef ∧
      ∃ (endPtr startPtr ret data : U256) (rest : List U256),
        origin.start.state.stack = endPtr :: startPtr :: ret :: data :: rest ∧
        call.start.state.stack = Nat.toU256 0x2e2e :: data :: (endPtr - startPtr) :: ret :: data :: rest ∧
        call.start.state.memory = origin.start.state.memory.write data.toNat
          ((endPtr - startPtr) + Nat.toU256 (2 ^ 256 - 32)).toBytes ∧
        data.toNat + 32 < 2 ^ 63 := by
  obtain ⟨origin, hOrigin, pDest, ⟨trace⟩⟩ := packetFinalizer_trace hcode hpc hcall hcallPc hpot
  have subRun := trace.subtract
  obtain ⟨endPtr, startPtr, tail, subStack⟩ := step_binary_inputs (op := .sub) rfl subRun
  have subEffect := step_binary (op := .sub) rfl subStack subRun
  have maskWord : finalizerMask.toU256 = Nat.toU256 (2 ^ 256 - 32) := by decide +kernel
  have maskRun := trace.pushMask
  have maskEffect := step_push maskRun
  have dupRaw := trace.dupRaw
  have dupRawEffect := step_dup (by rw [maskEffect.1, subEffect.1]; rfl) dupRaw
  let extent := endPtr - startPtr
  have atAdd : trace.n13.start.state.stack = extent :: finalizerMask.toU256 :: extent :: tail := by
    rw [dupRawEffect.1, maskEffect.1, subEffect.1]
  have addRun := trace.addMask
  have addEffect := step_binary (op := .add) rfl atAdd addRun
  have dupData := trace.dupData
  obtain ⟨data, dataAt⟩ := step_dup_input dupData
  rw [addEffect.1] at dataAt
  change tail[1]? = some data at dataAt
  obtain ⟨ret, rest, rfl⟩ : ∃ ret rest, tail = ret :: data :: rest := by
    cases tail with
    | nil => simp only [List.getElem?_nil, reduceCtorEq] at dataAt
    | cons ret words =>
      cases words with
      | nil => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at dataAt
      | cons word rest =>
        change some word = some data at dataAt
        cases dataAt
        exact ⟨ret, rest, rfl⟩
  have dupDataEffect := step_dup (by rw [addEffect.1]; rfl) dupData
  have atStore : trace.n15.start.state.stack = data :: (extent + finalizerMask.toU256) :: extent :: ret :: data :: rest := by
    rw [dupDataEffect.1, addEffect.1]
  have storeRun := trace.storeLength
  have storeEffect := step_mstore atStore storeRun
  have dupAlloc := trace.dupAlloc
  have dupAllocEffect := step_dup (by rw [storeEffect.1]; rfl) dupAlloc
  have pushAlloc := trace.pushAlloc
  have pushAllocEffect := step_push pushAlloc
  refine ⟨origin, hOrigin, pDest, endPtr, startPtr, ret, data, rest, ?_, ?_, ?_,
    mstore_addr_lt_of_potential storeRun atStore trace.potential⟩
  · rw [← trace.entryStack, subStack]
  · rw [pushAllocEffect.1, dupAllocEffect.1, storeEffect.1]
    rfl
  · rw [pushAllocEffect.2.1, dupAllocEffect.2.1, storeEffect.2.1, dupDataEffect.2.1,
      addEffect.2.1, dupRawEffect.2.1, maskEffect.2.1, subEffect.2.1,
      trace.entryMemory, maskWord]

/-- Recover the beforeSwap helper's actual packet, before proving the
encoder's selector and hook-address writes. -/
theorem beforeSwap_packet_fromFinalizer {F caller entry : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hc : caller ∈ Frame.Run.spine F.run) (hcaller : caller.start.pc = 0x3c65)
    (hentry : caller.parentNext = some entry)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∃ origin ∈ Frame.Run.spine F.run, origin.start.pc = 0x38ef ∧
      ∃ (endPtr startPtr allocRet data hookRet target newPtr : U256) (rest : List U256),
        origin.start.state.stack = endPtr :: startPtr :: allocRet :: data :: hookRet :: target :: rest ∧
        allocRet.toNat = 0x3c60 ∧ entry.start.state.stack = target :: data :: hookRet :: target :: rest ∧
        data.toNat + 32 < 2 ^ 63 ∧
        entry.start.state.memory.ByteEq ((origin.start.state.memory.write data.toNat
          ((endPtr - startPtr) + Nat.toU256 (2 ^ 256 - 32)).toBytes).write 64 newPtr.toBytes) := by
  obtain ⟨cont, hcont, hpcCont, data, hookRet, target, rest, hcontStack, hentryStack, hentryMem⟩ :=
    beforeSwap_helper_fromContinuation (hcode.trans code_eq_managerCode) hpc hc hcaller hentry
  obtain ⟨call, hcall, hcallPc, ptr, size, allocRet, dest, tail, allocStack,
      hallocRet, contStack, newPtr, allocMem, _, _⟩ :=
    beforeSwap_allocator_packet hcode hpc hcont hpcCont
  obtain ⟨origin, hOrigin, hOriginPc, endPtr, startPtr, ret, base, rest', originStack,
      finalStack, finalMem, dataBound⟩ :=
    packetFinalizer_beforeAllocator hcode hpc hcall hcallPc hpot
  rw [hcontStack] at contStack
  subst tail
  have aligned := finalStack.symm.trans allocStack
  simp only [List.cons.injEq] at aligned
  obtain ⟨_, _, _, hret, hdata, hrest⟩ := aligned
  rw [hret, hdata, hrest] at originStack
  rw [hdata] at finalMem dataBound
  refine ⟨origin, hOrigin, hOriginPc, endPtr, startPtr, allocRet, data, hookRet, target,
    newPtr, rest, originStack, hallocRet, hentryStack, dataBound, ?_⟩
  rw [hentryMem, ← finalMem]
  exact allocMem

end Blanc.Lift.UniswapV4.PoolManager
