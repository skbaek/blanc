import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapCopyCheck
import Blanc.Lift.UniswapV4.PoolManager.SwapPacketCopy
import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapHeaderEffects
import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapParams
import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapTarget
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRead
import Blanc.Lift.UniswapV4.PoolManager.HookPacketFinalizer
import Blanc.Lift.UniswapV4.PoolManager.HookAllocation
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
  obtain ⟨call, hc, site, fields⟩ :=
    hookAllocator_of_return beforeSwapAllocator_return_closed
      (fun _ h => by obtain ⟨_, h⟩ := Prod.mk.inj (List.mem_singleton.mp h); exact h)
      hcode hpc hx hxp
  exact ⟨call, hc, (Prod.mk.inj (List.mem_singleton.mp site)).1, fields⟩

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
      have hAfter := packetFinalizer_ret_at hcode hpc hjump
        (i := 7) (expected := 0x3efc) (by rw [after]; rfl) hget
      omega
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


/-- A hook packet writer stores the distance from the size word to the end of the packet. -/
theorem hook_packet_size_nat {data last : U256}
    (lo : data.toNat + 32 ≤ last.toNat) (hi : last.toNat < 2 ^ 101 + 64) :
    ((last - data) + Nat.toU256 (2 ^ 256 - 32)).toNat = last.toNat - (data.toNat + 32) := by
  have hle := U256.le_iff_toNat_le_toNat.mpr (show data.toNat ≤ last.toNat by omega)
  rw [WordBits.toNat_add_lt, U256.toNat_sub_eq_of_le _ _ hle, U256.toNat_toU256_of_lt (by decide)]
  have hsum : last.toNat - data.toNat + (2 ^ 256 - 32) =
      last.toNat - (data.toNat + 32) + 2 ^ 256 := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The shared swap parameter writer preserves the selector and pool key. -/
theorem swap_param_prefix {P Q : Memory} {data a b c : U256}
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
  have sizeBound := hook_packet_size_nat (Nat.le_trans (Nat.add_le_add_left (by decide) _) copyExtent) lastBound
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
  have keepParams := swap_param_prefix ptrHi paramMem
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
