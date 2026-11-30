import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapCopyCheck
import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapHeaderEffects
import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapParams
import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapTarget
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRead
import Blanc.Lift.WordInputs
import Blanc.Lift.UniswapV4.PoolManager.HookPacketTrace
import Blanc.Lift.UniswapV4.PoolManager.HookFreePtr
import Blanc.Lift.UniswapV4.PoolManager.HookPacketOrigin
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers

/-! # The beforeSwap callback packet

Recover the packet allocation and its inputs from the deployed manager's frame spine.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem allocatorReturn_mem {nd nx last : Frame.Run.Node} {f : SFunc}
    (hpn : nd.parentNext = some nx) (hrun : SFunc.RunSpine cert nx f (some last)) :
    last ∈ Frame.Run.spine nd.run := by
  have hs : (⟨some nd⟩ : SpineOrigin).At nd := by
    intro root hroot
    cases Option.some.inj hroot
    exact List.suffix_rfl
  exact ((hrun.returnAt (hs.next hpn)) nd rfl).subset (spine_self_mem last)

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
          ptr.toNat ≤ newPtr.toNat ∧ newPtr.toNat < 2 ^ 64 ∧ x ∈ Frame.Run.spine call.run := by
  obtain ⟨call, hcall, k, sub, g, hsite, hpn, hg, hrun,
    ⟨e, dest, he, _, _, _, hpop, ret, words, base, hret, hstack, hmatch, -⟩, _⟩ :=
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
    hret.symm.trans hxp, hxStack, _, ?_, hlow, hhigh, allocatorReturn_mem hpn hrun⟩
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
  reaches : call ∈ Frame.Run.spine origin.run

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
    hentryMemory, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpot n16 m16, ?_⟩⟩⟩
  · exact run_of_parentNext eSub cSub (by rw [pSub]; exact hopSub)
  · exact run_of_parentNext eMask cMask (by rw [pMask]; exact hopMask)
  · exact run_of_parentNext e12 c12 (by rw [p12]; exact hopDupRaw)
  · exact run_of_parentNext e13 c13 (by rw [p13]; exact hopAdd)
  · exact run_of_parentNext e14 c14 (by rw [p14]; exact hopData)
  · exact run_of_parentNext e15 c15 (by rw [p15]; exact hopStore)
  · exact run_of_parentNext e16 c16 (by rw [p16]; exact hopAlloc)
  · exact run_of_parentNext e17 c17 (by rw [p17]; exact hopPush)
  · rw [spine_of_parentNext_some eDest, spine_of_parentNext_some eSub, spine_of_parentNext_some eMask,
      spine_of_parentNext_some e12, spine_of_parentNext_some e13, spine_of_parentNext_some e14,
      spine_of_parentNext_some e15, spine_of_parentNext_some e16, spine_of_parentNext_some e17]
    repeat (first | exact spine_self_mem _ | apply List.mem_cons_of_mem)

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
        data.toNat + 32 < 2 ^ 63 ∧ call ∈ Frame.Run.spine origin.run := by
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
    mstore_addr_lt_of_potential storeRun atStore trace.potential, trace.reaches⟩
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
          ((endPtr - startPtr) + Nat.toU256 (2 ^ 256 - 32)).toBytes).write 64 newPtr.toBytes) ∧ entry ∈ Frame.Run.spine origin.run := by
  obtain ⟨cont, hcont, hpcCont, data, hookRet, target, rest, hcontStack, hentryStack, hentryMem, hentryReach⟩ :=
    beforeSwap_helper_fromContinuation (hcode.trans code_eq_managerCode) hpc hc hcaller hentry
  obtain ⟨call, hcall, hcallPc, ptr, size, allocRet, dest, tail, allocStack,
      hallocRet, contStack, newPtr, allocMem, _, _, hcontReach⟩ :=
    beforeSwap_allocator_packet hcode hpc hcont hpcCont
  obtain ⟨origin, hOrigin, hOriginPc, endPtr, startPtr, ret, base, rest', originStack,
      finalStack, finalMem, dataBound, hcallReach⟩ :=
    packetFinalizer_beforeAllocator hcode hpc hcall hcallPc hpot
  rw [hcontStack] at contStack
  subst tail
  have aligned := finalStack.symm.trans allocStack
  simp only [List.cons.injEq] at aligned
  obtain ⟨_, _, _, hret, hdata, hrest⟩ := aligned
  rw [hret, hdata, hrest] at originStack
  rw [hdata] at finalMem dataBound
  refine ⟨origin, hOrigin, hOriginPc, endPtr, startPtr, allocRet, data, hookRet, target,
    newPtr, rest, originStack, hallocRet, hentryStack, dataBound, ?_,
    spine_mem_spine_trans hcallReach (spine_mem_spine_trans hcontReach hentryReach)⟩
  rw [hentryMem, ← finalMem]
  exact allocMem

private theorem otherFinalizerReturn_ne {F x : Frame.Run.Node} {i : Nat} {ret : U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hslot : otherFinalizerReturnSlot x.start.pc = some i)
    (hget : x.start.state.stack[i]? = some ret) : ret.toNat ≠ 0x3c60 := by
  obtain ⟨a, ρ, words, base, hcheck, hstack, hmatch⟩ :=
    frame_spine_scan cert_check otherFinalizerReturn_closed (by decide) hcode hpc x hx
  simp only [otherFinalizerReturnOk, hslot] at hcheck
  cases ha : a[i]? with
  | none => rw [ha] at hcheck; cases hcheck
  | some v =>
    rw [ha] at hcheck
    cases v with
    | ret | unk => cases hcheck
    | const saved =>
      obtain ⟨w, hw, hmatchw⟩ := forall₂_getElem? hmatch ha
      have hi : i < words.length := (List.getElem?_eq_some_iff.mp hw).1
      rw [hstack, List.getElem?_append_left hi, hw, Option.some.injEq] at hget
      change w = saved at hmatchw
      rw [← hget, hmatchw]
      exact bne_iff_ne.mp hcheck

private theorem callerFinalizerWord {call sub : Frame.Run.Node} {dest ptr ret : U256}
    {frame rest : List U256} (hpop : PopBurn [dest] call.start.state sub.start.state)
    (hs : sub.start.state.stack = frame ++ ptr :: ret :: rest) :
    call.start.state.stack[frame.length + 2]? = some ret := by
  rw [hpop.stack_eq, List.singleton_append, List.getElem?_cons_succ, hs,
    List.getElem?_append_right (by omega), show frame.length + 1 - frame.length = 1 by omega]
  rfl

private theorem finalizerCallee_meta {k : Nat} {e : Entry} (hk : k = 44 ∨ k = 198)
    (he : cert.entries[k]? = some e) :
    e.rets = 1 ∧ e.frame.length = (if k = 44 then 4 else 9) := by
  rcases hk with rfl | rfl
  · have h : cert.entries[44]? = some ⟨0x306c, [.unk, .unk, .unk, .ret], 1⟩ := rfl
    rw [h, Option.some.injEq] at he
    subst e
    exact ⟨rfl, rfl⟩
  · have h : cert.entries[198]? =
        some ⟨0x3793, [.unk, .unk, .unk, .unk, .unk, .unk, .unk, .unk, .ret], 1⟩ := rfl
    rw [h, Option.some.injEq] at he
    subst e
    exact ⟨rfl, rfl⟩

/-- At the finalizer for beforeSwap, the preceding encoder call is the calldata
copy at `0x3c5f`. Its exact local run preserves the packet head below the copy
destination and returns its end pointer. -/
theorem beforeSwap_copy_return {F origin : Frame.Run.Node} {endPtr startPtr allocRet : U256}
    {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hOrigin : origin ∈ Frame.Run.spine F.run) (hOriginPc : origin.start.pc = 0x38ef)
    (originStack : origin.start.state.stack = endPtr :: startPtr :: allocRet :: rest)
    (hret : allocRet.toNat = 0x3c60)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∃ call ∈ Frame.Run.spine F.run, call.start.pc = 0x3c5f ∧
      ∃ (dest off len dst localRet : U256),
        call.start.state.stack = dest :: off :: len :: dst :: localRet :: startPtr :: allocRet :: rest ∧
        dst.toNat ≤ endPtr.toNat ∧ endPtr.toNat < 2 ^ 101 + 64 ∧
        origin.start.state.memory.AgreeOn 0 dst.toNat call.start.state.memory ∧
        origin ∈ Frame.Run.spine call.run := by
  obtain ⟨call, hcall, k, sub, g, hsite, hpn, hg, hrun,
    ⟨e, dest, he, _, _, _, hpop, localRet, frame, base, _, calleeStack, hmatch, result, hlen, hresult⟩, _⟩ :=
    origin_38ef_callee hcode hpc hOrigin hOriginPc
  simp only [origin38efSites, List.mem_cons, List.not_mem_nil, or_false] at hsite
  have hk : k = 44 ∨ k = 198 := by
    rcases hsite with h | h | h | h
    · exact .inl (congrArg Prod.snd h)
    · exact .inl (congrArg Prod.snd h)
    · exact .inr (congrArg Prod.snd h)
    · exact .inr (congrArg Prod.snd h)
  have hmeta := finalizerCallee_meta hk he
  rw [hmeta.1] at hlen
  rcases result with _ | ⟨out, _ | _⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  have hbase : base = startPtr :: allocRet :: rest := (List.cons.inj (hresult.symm.trans originStack)).2
  rw [hbase] at calleeStack
  have hget := callerFinalizerWord hpop calleeStack
  rw [← hmatch.length, hmeta.2] at hget
  have hgood : call.start.pc = 0x3c5f ∧ k = 44 := by
    rcases hsite with h | h | h | h
    · exact Prod.mk.inj h
    · obtain ⟨hp, hk⟩ := Prod.mk.inj h
      rw [hk, if_pos rfl] at hget
      exact False.elim (otherFinalizerReturn_ne hcode hpc hcall (by rw [hp]; rfl) hget hret)
    · obtain ⟨hp, hk⟩ := Prod.mk.inj h
      rw [hk, if_neg (by decide : 198 ≠ 44)] at hget
      exact False.elim (otherFinalizerReturn_ne hcode hpc hcall (by rw [hp]; rfl) hget hret)
    · obtain ⟨hp, hk⟩ := Prod.mk.inj h
      rw [hk, if_neg (by decide : 198 ≠ 44)] at hget
      exact False.elim (otherFinalizerReturn_ne hcode hpc hcall (by rw [hp]; rfl) hget hret)
  obtain ⟨hcallPc, rfl⟩ := hgood
  have he44 : cert.entries[44]? = some ⟨0x306c, [.unk, .unk, .unk, .ret], 1⟩ := rfl
  rw [he44, Option.some.injEq] at he
  subst e
  rw [show cert.prog[44]? = some t_306c_c44 from rfl, Option.some.injEq] at hg
  subst g
  have hframeLen : frame.length = 4 := hmatch.length.symm
  rcases frame with _ | ⟨off, _ | ⟨len, _ | ⟨dst, _ | ⟨saved, _ | _⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hframeLen <;> try omega
  have hsub : sub ∈ Frame.Run.spine F.run := spine_mem_spine_trans hcall (by
    rw [spine_of_parentNext_some hpn]
    exact List.mem_cons_of_mem _ (spine_self_mem sub))
  obtain ⟨hdst, hlen⟩ := c44_bounds_lt_100 hrun calleeStack
    (fun node hn => hpot node (spine_mem_spine_trans hsub hn))
  obtain ⟨last, hlast, hlo, hhi, hbytes⟩ :=
    (c44_prefix_spec (P := fun _ => True) hrun rfl calleeStack
      (Memory.ByteEq.refl _) hdst hlen).2 origin rfl
  have hEnd : last = endPtr := (List.cons.inj (hlast.symm.trans originStack)).1
  subst last
  refine ⟨call, hcall, hcallPc, dest, off, len, dst, saved, ?_, hlo, ?_, ?_, allocatorReturn_mem hpn hrun⟩
  · rw [hpop.stack_eq, calleeStack, List.singleton_append]
    rfl
  · omega
  · rw [← hpop.memory_eq]
    exact hbytes

private def beforeSwapCopyPath : List (Nat × NextOp) :=
  [(0x3c4d, .push [0x01, 0x40] (by decide)), (0x3c50, .push [0x01, 0x44] (by decide)),
   (0x3c53, .plain (.dup 5)), (0x3c54, .plain .add), (0x3c55, .plain .mstore),
   (0x3c56, .push [0x01, 0x64] (by decide)), (0x3c59, .plain (.dup 4)),
   (0x3c5a, .plain .add), (0x3c5b, .plain (.swap 1)),
   (0x3c5c, .push [0x30, 0x6c] (by decide))]

private def beforeSwapCopyTable : List (Nat × Nat) :=
  (0x3c4d, 0x3c4c) :: hookTraceTable 0x3c5f beforeSwapCopyPath

private theorem beforeSwapCopyTable_ok :
    startsAllAt (predOkT beforeSwapCopyTable) 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem beforeSwapCopyPath_ok :
    nextTraceOk decT (hookTracePred beforeSwapCopyTable) 0x3c5f beforeSwapCopyPath = true := by
  decide +kernel

private theorem beforeSwap_copy_tail_trace {F call : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hc : call ∈ Frame.Run.spine F.run) (hcall : call.start.pc = 0x3c5f) :
    ∃ first ∈ Frame.Run.spine F.run, first.start.pc = 0x3c4c ∧
      ∃ next, next.start.state.stack = first.start.state.stack ∧
        next.start.state.memory = first.start.state.memory ∧
        NextTrace (beforeSwapCopyPath.map Prod.snd) next call ∧ next ∈ Frame.Run.spine first.run := by
  obtain ⟨next, hnext, hnextPc, htrace⟩ := hookNextTrace_back hcode hpc hc hcall
    beforeSwapCopyTable_ok beforeSwapCopyPath_ok
  change next.start.pc = 0x3c4d at hnextPc
  obtain ⟨first, hfirst, hpn, hfirstPc, hfirstCode⟩ :=
    spine_backT beforeSwapCopyTable_ok (hcode.trans code_eq_managerCode) hpc hnext hnextPc
      (by decide) (p0 := 0x3c4c) ⟨by decide, by decide +kernel⟩
  have hop : first.start.context.code.getOp first.start.pc = some (.jump .jumpdest) := by
    rw [hfirstCode, hfirstPc, ← code_eq_managerCode]
    exact op_jump (by decide +kernel)
  obtain ⟨running, hrun, _, hstate⟩ := parentNext_jumpOp hop hpn
  have hb := (jumpdest_run hrun).2.2
  exact ⟨first, hfirst, hfirstPc, next, by rw [← hstate]; exact hb.stack_eq,
    by rw [← hstate]; exact hb.memory_eq, htrace,
    by rw [spine_of_parentNext_some hpn]; exact List.mem_cons_of_mem _ (spine_self_mem next)⟩

/-- The tail of the beforeSwap builder sets the dynamic calldata offset and
passes the copy destination computed from its original packet pointer. -/
theorem beforeSwap_copy_tail_fields {F call : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hc : call ∈ Frame.Run.spine F.run) (hcall : call.start.pc = 0x3c5f)
    {dest off len dst localRet ptr : U256} {rest : List U256}
    (hstack : call.start.state.stack = dest :: off :: len :: dst :: localRet :: ptr :: rest) :
    ∃ head ∈ Frame.Run.spine F.run, head.start.pc = 0x3c4c ∧
      head.start.state.stack = len :: off :: localRet :: ptr :: rest ∧
      dst = ptr + Bytes.toU256 [0x01, 0x64] ∧
      call.start.state.memory = head.start.state.memory.write
        (ptr + Bytes.toU256 [0x01, 0x44]).toNat (Bytes.toU256 [0x01, 0x40]).toBytes ∧ call ∈ Frame.Run.spine head.run := by
  obtain ⟨head, hhead, hpHead, first, hfirstStack, hfirstMem, htrace, hfirstReach⟩ :=
    beforeSwap_copy_tail_trace hcode hpc hc hcall
  have hReach := spine_mem_spine_trans hfirstReach htrace.end_mem
  simp only [beforeSwapCopyPath, List.map_cons, List.map_nil] at htrace
  obtain ⟨n1, _, _, push140, htrace⟩ := htrace
  obtain ⟨n2, _, _, push144, htrace⟩ := htrace
  obtain ⟨n3, _, _, dup5, htrace⟩ := htrace
  obtain ⟨n4, _, _, add144, htrace⟩ := htrace
  obtain ⟨n5, _, _, store, htrace⟩ := htrace
  obtain ⟨n6, _, _, push164, htrace⟩ := htrace
  obtain ⟨n7, _, _, dup4, htrace⟩ := htrace
  obtain ⟨n8, _, _, add164, htrace⟩ := htrace
  obtain ⟨n9, _, _, swap1, htrace⟩ := htrace
  obtain ⟨last, _, _, pushCopy, heq⟩ := htrace
  change last = call at heq
  subst last
  have push140Effect := step_push push140
  have push144Effect := step_push push144
  obtain ⟨packet, hpacket⟩ := step_dup_input dup5
  rw [push144Effect.1, push140Effect.1, hfirstStack] at hpacket
  change head.start.state.stack[3]? = some packet at hpacket
  generalize hraw : head.start.state.stack = raw at hpacket
  obtain ⟨copyLen, copyOff, copyRet, tail, hrawShape⟩ :
      ∃ l o r tail, raw = l :: o :: r :: packet :: tail := by
    rcases raw with _ | ⟨l, _ | ⟨o, _ | ⟨r, _ | ⟨w, tail⟩⟩⟩⟩ <;>
      simp only [List.getElem?_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, reduceCtorEq] at hpacket
    subst w
    exact ⟨l, o, r, tail, rfl⟩
  have hheadStack := hraw.trans hrawShape
  have dup5Effect := step_dup (by rw [push144Effect.1, push140Effect.1, hfirstStack, hheadStack]; rfl) dup5
  have hAdd144 : n3.start.state.stack = packet :: Bytes.toU256 [0x01, 0x44] ::
      Bytes.toU256 [0x01, 0x40] :: copyLen :: copyOff :: copyRet :: packet :: tail := by
    rw [dup5Effect.1, push144Effect.1, push140Effect.1, hfirstStack, hheadStack]
  have add144Effect := step_binary (op := .add) rfl hAdd144 add144
  have storeEffect := step_mstore add144Effect.1 store
  have push164Effect := step_push push164
  have dup4Effect := step_dup (by rw [push164Effect.1, storeEffect.1]; rfl) dup4
  have hAdd164 : n7.start.state.stack = packet :: Bytes.toU256 [0x01, 0x64] ::
      copyLen :: copyOff :: copyRet :: packet :: tail := by
    rw [dup4Effect.1, push164Effect.1, storeEffect.1]
  have add164Effect := step_binary (op := .add) rfl hAdd164 add164
  have swap1Effect := step_swap add164Effect.1 rfl swap1
  have pushCopyEffect := step_push pushCopy
  have hcalc : call.start.state.stack = Bytes.toU256 [0x30, 0x6c] ::
      copyOff :: copyLen :: (packet + Bytes.toU256 [0x01, 0x64]) :: copyRet :: packet :: tail := by
    rw [pushCopyEffect.1, swap1Effect.1]
    rfl
  have hm : call.start.state.memory = head.start.state.memory.write
      (packet + Bytes.toU256 [0x01, 0x44]).toNat (Bytes.toU256 [0x01, 0x40]).toBytes := by
    rw [pushCopyEffect.2.1, swap1Effect.2.1, add164Effect.2.1, dup4Effect.2.1, push164Effect.2.1,
      storeEffect.2.1, add144Effect.2.1, dup5Effect.2.1, push144Effect.2.1, push140Effect.2.1, hfirstMem]
  have heq := hcalc.symm.trans hstack
  simp only [List.cons.injEq] at heq
  obtain ⟨_, hoff, hlen, hdst, hret, hptr, htail⟩ := heq
  refine ⟨head, hhead, hpHead, ?_, ?_, ?_, hReach⟩
  · rw [hheadStack, hlen, hoff, hret, hptr, htail]
  · rw [hptr] at hdst
    exact hdst.symm
  · rw [← hptr]
    exact hm


private theorem beforeSwap_key_stack {start : Frame.Run.Node} (hw : MemWatchNode start)
    (hpc : start.start.pc = 0x3b7e) :
    ∃ off len params hook key rest, start.start.state.stack = off :: len :: params :: hook :: key :: rest ∧
      key.toNat = 0xa0 := by
  obtain ⟨key, hk, hkNat⟩ := memWatch_const_at hw (idx := 4) (c := 0xa0) fun ptr st h => by
    rw [hpc] at h
    simp only [watchPcOk, if_neg (by decide : ¬ (0x3b7e : Nat) < 0x0623), Bool.and_eq_true] at h
    exact h.2
  generalize hs : start.start.state.stack = stack at hk
  rcases stack with _ | ⟨off, _ | ⟨len, _ | ⟨params, _ | ⟨hook, _ | ⟨w, tail⟩⟩⟩⟩⟩ <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil,
      Option.some.injEq, reduceCtorEq] at hk
  subst w
  exact ⟨off, len, params, hook, key, tail, rfl, hkNat⟩

/-- A parameter encoder carrying the beforeSwap allocator return comes from
the beforeSwap header. The other physical jump carries a different return. -/
theorem beforeSwap_header_fromParams {F params helper : Frame.Run.Node}
    {raw dest len off localRet ptr allocRet : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hparams : params ∈ Frame.Run.spine F.run) (hpParams : params.start.pc = 0x3c16)
    (hhelper : helper ∈ Frame.Run.spine params.run) (hpHelper : helper.start.pc = 0x3f25)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hstack : params.start.state.stack = raw :: dest :: len :: off :: localRet :: ptr :: allocRet :: rest)
    (hret : allocRet.toNat = 0x3c60) :
    ∃ start ∈ Frame.Run.spine F.run, start.start.pc = 0x3b7e ∧
      ∃ hook key tail, start.start.state.stack = off :: len :: raw :: hook :: key :: tail ∧
        key.toNat = 0xa0 ∧
        rest = ptr :: Bytes.toU256 [0x3c, 0x66] :: hook :: key :: tail ∧
        0x140 ≤ ptr.toNat ∧ ptr.toNat < 2 ^ 64 ∧
        (params.start.state.memory.read (ptr.toNat + 0x20) 4).1 = [0x57, 0x5e, 0x24, 0xb4] ∧
        params.start.state.memory.wordAt (ptr.toNat + 0xc4) =
          (start.start.state.memory.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)) := by
  obtain ⟨jump, hjump, hnext, alternatives, jumpDest, jumpTail, jumpStack, _, kept, _⟩ :=
    jumpIn_3c16_pred hcode hpc hparams hpParams
  have jumpPc : jump.start.pc = 0x3c15 := by
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at alternatives
    rcases alternatives with direct | after
    · exact direct
    · exfalso
      have hget : jump.start.state.stack[7]? = some allocRet := by
        rw [jumpStack, ← kept, hstack]
        rfl
      exact otherFinalizerReturn_ne hcode hpc hjump (by rw [after]; rfl) hget hret
  obtain ⟨start, hstart, hStartPc, body, reaches⟩ :=
    beforeSwap_header_trace hcode hpc hjump jumpPc hnext jumpStack
  have hw := memWatch_of_reachesHook hcode hpc hpot hstart
    ⟨helper, spine_mem_spine_trans reaches hhelper, hpHelper⟩
  obtain ⟨plo, phi⟩ := memWatch_ge140 hw (by rw [hStartPc]; decide)
  obtain ⟨oldOff, oldLen, oldParams, hook, key, tail, hStartStack, hk⟩ :=
    beforeSwap_key_stack hw hStartPc
  obtain ⟨encodedStack, sel, keyWord⟩ := beforeSwap_header_effect body hStartStack hk plo phi
  have matched := encodedStack.symm.trans hstack
  simp only [List.cons.injEq] at matched
  obtain ⟨hraw, _, hlen, hoff, _, hptr, _, htail⟩ := matched
  subst raw
  subst len
  subst off
  subst ptr
  subst rest
  exact ⟨start, hstart, hStartPc, hook, key, tail, hStartStack, hk, rfl, plo, phi, sel, keyWord⟩


private theorem beforeSwap_size_nat {data last : U256}
    (lo : data.toNat + 0x164 ≤ last.toNat) (hi : last.toNat < 2 ^ 101 + 64) :
    ((last - data) + Nat.toU256 (2 ^ 256 - 32)).toNat = last.toNat - (data.toNat + 32) := by
  have hle := U256.le_iff_toNat_le_toNat.mpr (show data.toNat ≤ last.toNat by omega)
  rw [WordBits.toNat_add_lt, U256.toNat_sub_eq_of_le _ _ hle, U256.toNat_toU256_of_lt (by decide)]
  have hsum : last.toNat - data.toNat + (2 ^ 256 - 32) =
      last.toNat - (data.toNat + 32) + 2 ^ 256 := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem beforeSwap_param_bytes {P Q : Memory} {data a b c : U256}
    (hi : data.toNat < 2 ^ 64)
    (heffect : Q.ByteEq (((P.write (data + Bytes.toU256 [0xe4]).toNat a.toBytes).write
      (data + Bytes.toU256 [0x01, 0x04]).toNat b.toBytes).write
      (data + Bytes.toU256 [0x01, 0x24]).toNat c.toBytes)) :
    Q.AgreeOn (data.toNat + 32) (data.toNat + 0xe4) P := by
  have offset (bs : Bytes) (bound : bs.toU256.toNat < 0x200) :
      (data + bs.toU256).toNat = data.toNat + bs.toU256.toNat := by
    rw [WordBits.toNat_add_lt, Nat.mod_eq_of_lt (by omega)]
  apply Memory.agreeOn_of_byteEq_left heffect
  apply Memory.AgreeOn.trans (Memory.agreeOn_write_of_ge _ _ _ _ _ ?_)
  · apply Memory.AgreeOn.trans (Memory.agreeOn_write_of_ge _ _ _ _ _ ?_)
    · apply Memory.agreeOn_write_of_ge
      rw [offset _ (by decide), show (Bytes.toU256 [0xe4]).toNat = 0xe4 by decide]
    · rw [offset _ (by decide), show (Bytes.toU256 [0x01, 0x04]).toNat = 0x104 by decide]
      omega
  · rw [offset _ (by decide), show (Bytes.toU256 [0x01, 0x24]).toNat = 0x124 by decide]
    omega

/-- The returned packet contains the beforeSwap selector and the masked hook
word from the encoder's original pool key. -/
theorem beforeSwap_packet_bytes {F caller entry : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hc : caller ∈ Frame.Run.spine F.run) (hcaller : caller.start.pc = 0x3c65)
    (hentry : caller.parentNext = some entry) (hpEntry : entry.start.pc = 0x3f25)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∃ start ∈ Frame.Run.spine F.run, start.start.pc = 0x3b7e ∧
      ∃ off len raw hook key data hookRet tail, start.start.state.stack = off :: len :: raw :: hook :: key :: tail ∧
        key.toNat = 0xa0 ∧ entry.start.state.stack = hook :: data :: hookRet :: hook :: key :: tail ∧
        data.toNat < 2 ^ 63 ∧ 196 ≤ (entry.start.state.memory.wordAt data.toNat).toNat ∧
        (entry.start.state.memory.read (data.toNat + 32) 4).1 = [0x57, 0x5e, 0x24, 0xb4] ∧
        entry.start.state.memory.wordAt (data.toNat + 0xc4) =
          (start.start.state.memory.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)) := by
  obtain ⟨origin, ho, hpO, last, ptr, allocRet, data, hookRet, target, newPtr, tail,
    originStack, hret, entryStack, dataBound, finalMem, entryReach⟩ :=
    beforeSwap_packet_fromFinalizer hcode hpc hc hcaller hentry hpot
  obtain ⟨copy, hCopy, hpCopy, d, off, len, dst, localRet, copyStack, copyExtent, lastBound, copyMem,
    originReach⟩ := beforeSwap_copy_return hcode hpc ho hpO originStack hret hpot
  obtain ⟨copyHead, hCopyHead, hpCopyHead, copyHeadStack, copyDst, tailWrite, copyReach⟩ :=
    beforeSwap_copy_tail_fields hcode hpc hCopy hpCopy copyStack
  obtain ⟨params, hp, hpP, paramsReach, raw, paramRet, a, b, c, paramsStack, paramMem⟩ :=
    beforeSwap_params_fromHead hcode hpc hCopyHead hpCopyHead copyHeadStack
  have wholeReach := spine_mem_spine_trans paramsReach
    (spine_mem_spine_trans copyReach (spine_mem_spine_trans originReach entryReach))
  obtain ⟨start, hstart, hpS, hook, key, rest, startStack, keySlot, fields, ptrLo, ptrHi, selector, keyWord⟩ :=
    beforeSwap_header_fromParams hcode hpc hp hpP wholeReach hpEntry hpot paramsStack hret
  simp only [List.cons.injEq] at fields
  obtain ⟨sameData, _, sameHook, sameTail⟩ := fields
  subst ptr
  subst target
  subst tail
  have offset (bs : Bytes) (bound : bs.toU256.toNat < 0x200) :
      (data + bs.toU256).toNat = data.toNat + bs.toU256.toNat := by
    rw [WordBits.toNat_add_lt, Nat.mod_eq_of_lt (by omega)]
  have dstNat : dst.toNat = data.toNat + 0x164 := by
    rw [copyDst, offset _ (by decide)]
    rfl
  rw [dstNat] at copyExtent
  let size := (last - data) + Nat.toU256 (2 ^ 256 - 32)
  have storedSize : entry.start.state.memory.wordAt data.toNat = size := by
    rw [Memory.wordAt_eq_of_byteEq finalMem, Memory.wordAt_write_disjoint, Memory.wordAt_write_self]
    left
    rw [U256.length_toBytes]
    omega
  have sizeBound := beforeSwap_size_nat copyExtent lastBound
  have keepAlloc : entry.start.state.memory.AgreeOn (data.toNat + 32) (data.toNat + 0xe4)
      origin.start.state.memory := Memory.agreeOn_of_byteEq_left finalMem
    (agreeOn_packet_after_alloc_writes _ _ _ size newPtr (by omega))
  have keepCopy := copyMem.mono (show 0 ≤ data.toNat + 32 by omega)
    (show data.toNat + 0xe4 ≤ dst.toNat by rw [dstNat]; omega)
  have keepTail : copy.start.state.memory.AgreeOn (data.toNat + 32) (data.toNat + 0xe4)
      copyHead.start.state.memory := by
    rw [tailWrite]
    apply Memory.agreeOn_write_of_ge
    rw [offset _ (by decide), show (Bytes.toU256 [0x01, 0x44]).toNat = 0x144 by decide]
    omega
  have keepParams := beforeSwap_param_bytes ptrHi paramMem
  have keep := keepAlloc.trans (keepCopy.trans (keepTail.trans keepParams))
  refine ⟨start, hstart, hpS, off, len, raw, hook, key, data, hookRet, rest, startStack, keySlot, entryStack, by omega,
    ?_, ?_, ?_⟩
  · rw [storedSize]
    change size.toNat = _ at sizeBound
    omega
  · exact (Memory.read_eq_of_agreeOn (keep.mono (Nat.le_refl _) (by omega))).trans selector
  · exact (Memory.wordAt_eq_of_agreeOn (keep.mono (by omega) (by omega))).trans keyWord


private theorem beforeSwap_selector :
    (Bytes.toU256 [0x57, 0x5e, 0x24, 0xb4]).toNat = Blanc.V4.HookCallback.beforeSwap.selector := by
  decide +kernel

/-- An actual helper entered from beforeSwap carries the matching callback
selector and target in every manager frame run. -/
theorem beforeSwap_packet_at_entry {F call entry : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hc : call ∈ Frame.Run.spine F.run) (hcall : call.start.pc = 0x3c65)
    (hn : call.parentNext = some entry) (hp : entry.start.pc = 0x3f25)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    HookPacketAtEntry entry := by
  obtain ⟨head, hhead, hpcHead, off, len, raw, hook, key, data, ret, rest, headStack, keySlot, entryStack,
    bound, size, selector, hookWord⟩ := beforeSwap_packet_bytes hcode hpc hc hcall hn hp hpot
  have target := beforeSwap_target_fromHeader hcode hpc hhead hpcHead headStack keySlot
  exact hookPacketAtEntry_of_reads .beforeSwap hook data ret (hook :: key :: rest) [0x57, 0x5e, 0x24, 0xb4]
    entryStack bound size selector beforeSwap_selector (congrArg U256.toAddress (hookWord.trans target.symm))

end Blanc.Lift.UniswapV4.PoolManager
