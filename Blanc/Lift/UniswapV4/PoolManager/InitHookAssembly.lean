import Blanc.Lift.UniswapV4.PoolManager.InitHookHeaders
import Blanc.Lift.UniswapV4.PoolManager.InitHookTailFields
import Blanc.Lift.UniswapV4.PoolManager.InitHookTargets
import Blanc.Lift.UniswapV4.PoolManager.HookFreePtr
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRead

/-! # Match both initialization callback packets on the actual spine -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem beforeInit_head_inputs {F head entry : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hh : head ∈ Frame.Run.spine F.run) (hpHead : head.start.pc = 0x12ef)
    (reaches : entry ∈ Frame.Run.spine head.run) (hpEntry : entry.start.pc = 0x3f25)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∃ target rawPrice currency1Ptr feePtr hookPtr key rest,
      head.start.state.stack = target :: rawPrice :: currency1Ptr :: feePtr :: hookPtr :: key :: rest ∧
      key.toNat = 0xa0 ∧
      0x140 ≤ (head.start.state.memory.wordAt 64).toNat ∧ (head.start.state.memory.wordAt 64).toNat < 2 ^ 64 := by
  have watch := memWatch_of_reachesHook hcode hpc hpot hh ⟨entry, reaches, hpEntry⟩
  obtain ⟨lo, hi⟩ := memWatch_ge140 watch (by rw [hpHead]; decide)
  obtain ⟨key, keyAt, keyNat⟩ := memWatch_const_at watch (idx := 5) (c := 0xa0) fun ptr st checked => by
    rw [hpHead] at checked
    simp only [watchPcOk, if_neg (by decide : ¬ (0x12ef : Nat) < 0x0623), Bool.and_eq_true] at checked
    exact checked.2.2
  generalize hstack : head.start.state.stack = words at keyAt
  rcases words with _ | ⟨target, _ | ⟨rawPrice, _ | ⟨currency1Ptr, _ | ⟨feePtr, _ |
    ⟨hookPtr, _ | ⟨word, rest⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil,
      Option.some.injEq, reduceCtorEq] at keyAt
  subst word
  exact ⟨target, rawPrice, currency1Ptr, feePtr, hookPtr, key, rest, rfl, keyNat, lo, hi⟩

private theorem afterInit_head_inputs {F head entry : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hh : head ∈ Frame.Run.spine F.run) (hpHead : head.start.pc = 0x1203)
    (reaches : entry ∈ Frame.Run.spine head.run) (hpEntry : entry.start.pc = 0x3f25)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∃ target key tick price rest,
      head.start.state.stack = target :: key :: tick :: price :: Bytes.toU256 [0x20] :: rest ∧
      key.toNat = 0xa0 ∧
      0x140 ≤ (head.start.state.memory.wordAt 64).toNat ∧ (head.start.state.memory.wordAt 64).toNat < 2 ^ 64 := by
  have watch := memWatch_of_reachesHook hcode hpc hpot hh ⟨entry, reaches, hpEntry⟩
  obtain ⟨lo, hi⟩ := memWatch_ge140 watch (by rw [hpHead]; decide)
  obtain ⟨key, keyAt, keyNat⟩ := memWatch_const_at watch (idx := 1) (c := 0xa0) fun ptr st checked => by
    rw [hpHead] at checked
    simp only [watchPcOk, if_neg (by decide : ¬ (0x1203 : Nat) < 0x0623), Bool.and_eq_true] at checked
    exact checked.2
  obtain ⟨width, widthAt, widthNat⟩ := initHook_stack_const hcode hpc hh (by rw [hpHead]; rfl)
  have widthWord : width = Bytes.toU256 [0x20] := U256.toNat_inj _ _ (widthNat.trans (by decide))
  subst width
  generalize hstack : head.start.state.stack = words at keyAt widthAt
  rcases words with _ | ⟨target, _ | ⟨keyWord, _ | ⟨tick, _ | ⟨price, _ | ⟨word, rest⟩⟩⟩⟩⟩ <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil,
      Option.some.injEq, reduceCtorEq] at keyAt widthAt
  subst keyWord
  subst word
  exact ⟨target, key, tick, price, rest, rfl, keyNat, lo, hi⟩

private theorem initPacket_after_alloc_writes {entry : Frame.Run.Node}
    {N P : Memory} {ptr size free target ret : U256} {rest : List U256}
    (callback : Blanc.V4.HookCallback) {sel : Bytes}
    (stack : entry.start.state.stack = target :: ptr :: ret :: rest)
    (lo : 0x140 ≤ ptr.toNat) (hi : ptr.toNat < 2 ^ 64)
    (memory : entry.start.state.memory.ByteEq ((N.write ptr.toNat size.toBytes).write 64 free.toBytes))
    (keep : N.AgreeOn (ptr.toNat + 32) (ptr.toNat + 0xe4) P)
    (sizeOK : 196 ≤ size.toNat)
    (selector : (P.read (ptr.toNat + 0x20) 4).1 = sel)
    (selOK : (Bytes.toU256 sel).toNat = callback.selector)
    (targetWord : P.wordAt (ptr.toNat + 0xc4) = target) :
    HookPacketAtEntry entry := by
  have sized : entry.start.state.memory.wordAt ptr.toNat = size := by
    rw [Memory.wordAt_eq_of_byteEq memory, Memory.wordAt_write_disjoint, Memory.wordAt_write_self]
    left
    rw [U256.length_toBytes]
    omega
  have payload : entry.start.state.memory.AgreeOn (ptr.toNat + 32) (ptr.toNat + 0xe4) P :=
    (Memory.agreeOn_of_byteEq_left memory
      (agreeOn_packet_after_alloc_writes N ptr.toNat _ size free (by omega))).trans keep
  refine hookPacketAtEntry_of_reads_no_wrap callback target ptr ret rest sel stack (by omega)
    (by rw [sized]; exact sizeOK) ?_ selOK ?_
  · exact (Memory.read_eq_of_agreeOn (payload.mono (Nat.le_refl _) (by omega))).trans selector
  · rw [Memory.wordAt_eq_of_agreeOn (payload.mono (by omega) (by omega)), targetWord]

private theorem initPacket_keeps_later_word (M : Memory) (ptr val : U256) (bs : Bytes)
    (hi : ptr.toNat < 2 ^ 64) (loOffset : 0xe4 ≤ bs.toU256.toNat) (hiOffset : bs.toU256.toNat < 0x200) :
    (M.write (ptr + bs.toU256).toNat val.toBytes).AgreeOn (ptr.toNat + 32) (ptr.toNat + 0xe4) M := by
  apply Memory.agreeOn_write_of_ge
  rw [WordBits.toNat_add_lt, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem beforeInit_selector :
    (Bytes.toU256 [0xdc, 0x98, 0x35, 0x4e]).toNat = Blanc.V4.HookCallback.beforeInitialize.selector := by
  decide +kernel

private theorem afterInit_selector :
    (Bytes.toU256 [0x6f, 0xe7, 0xe6, 0xeb]).toNat = Blanc.V4.HookCallback.afterInitialize.selector := by
  decide +kernel

/-- The physical beforeInitialize allocator site supplies the matching hook packet. -/
theorem beforeInit_packet_at_entry {F alloc entry : Frame.Run.Node} {dest ptr size saved free : U256}
    {rest : List U256} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (ha : alloc ∈ Frame.Run.spine F.run) (hpAlloc : alloc.start.pc = 0x138f)
    (hpEntry : entry.start.pc = 0x3f25) (reaches : entry ∈ Frame.Run.spine alloc.run)
    (allocStack : alloc.start.state.stack = dest :: ptr :: size :: saved :: rest)
    (entryStack : entry.start.state.stack = rest)
    (entryMem : entry.start.state.memory.ByteEq (alloc.start.state.memory.write 64 free.toBytes))
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    HookPacketAtEntry entry := by
  obtain ⟨body, hb, hpBody, bodyReach, target, ret, rawPrice, currency1Ptr, feePtr, hookPtr, keyPtr, price, tail, bodyStack, passed, atAlloc⟩ :=
    beforeInit_tail_fields hcode hpc ha hpAlloc hpEntry reaches allocStack
  obtain ⟨head, hh, hpHead, trace, headReach⟩ := beforeInit_header_trace hcode hpc hb hpBody
  obtain ⟨target0, rawPrice0, currency1Ptr0, feePtr0, hookPtr0, key0, words, headStack, keySlot, lo, hi⟩ :=
    beforeInit_head_inputs hcode hpc hh hpHead (spine_mem_spine_trans headReach bodyReach) hpEntry hpot
  obtain ⟨encoded, selector, hookWord⟩ := beforeInit_header_effect trace headStack keySlot lo hi
  have aligned := encoded.symm.trans bodyStack
  have targetEq := (List.cons.inj aligned).1
  have ptrEq := (List.cons.inj (List.cons.inj aligned).2).1
  subst ptr
  obtain ⟨targetRead, _, headTarget, readWord⟩ := beforeInit_target_fromHeader hcode hpc hh hpHead
    (spine_mem_spine_trans headReach bodyReach) hpEntry hpot
  have targetLoaded : targetRead = target := (List.cons.inj (headTarget.symm.trans headStack)).1.trans targetEq
  have hook : body.start.state.memory.wordAt ((head.start.state.memory.wordAt 64).toNat + 0xc4) = target :=
    hookWord.trans (readWord.symm.trans targetLoaded)
  let ptr := head.start.state.memory.wordAt 64
  change ptr.toNat < 2 ^ 64 at hi
  let N := body.start.state.memory.write (ptr + Bytes.toU256 [0xe4]).toNat price.toBytes
  have keep : N.AgreeOn (ptr.toNat + 32) (ptr.toNat + 0xe4) body.start.state.memory :=
    initPacket_keeps_later_word _ ptr _ [0xe4] hi (by decide) (by decide)
  have memory : entry.start.state.memory.ByteEq
      ((N.write ptr.toNat (Bytes.toU256 [0xe4]).toBytes).write 64 free.toBytes) :=
    Memory.byteEq_trans entryMem (Memory.byteEq_write_congr atAlloc _ _)
  exact initPacket_after_alloc_writes .beforeInitialize (entryStack.trans passed) lo hi
    memory keep (by decide) selector beforeInit_selector hook

/-- The physical afterInitialize allocator site supplies the matching hook packet. -/
theorem afterInit_packet_at_entry {F alloc entry : Frame.Run.Node} {dest ptr size saved free : U256}
    {rest : List U256} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (ha : alloc ∈ Frame.Run.spine F.run) (hpAlloc : alloc.start.pc = 0x12a9)
    (hpEntry : entry.start.pc = 0x3f25) (reaches : entry ∈ Frame.Run.spine alloc.run)
    (allocStack : alloc.start.state.stack = dest :: ptr :: size :: saved :: rest)
    (entryStack : entry.start.state.stack = rest)
    (entryMem : entry.start.state.memory.ByteEq (alloc.start.state.memory.write 64 free.toBytes))
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    HookPacketAtEntry entry := by
  obtain ⟨body, hb, hpBody, bodyReach, tick, target, ret, price, tail, bodyStack, passed, atAlloc⟩ :=
    afterInit_tail_fields hcode hpc ha hpAlloc hpEntry reaches allocStack
  obtain ⟨head, hh, hpHead, trace, headReach⟩ := afterInit_header_trace hcode hpc hb hpBody
  obtain ⟨target0, key0, tick0, price0, words, headStack, keySlot, lo, hi⟩ :=
    afterInit_head_inputs hcode hpc hh hpHead (spine_mem_spine_trans headReach bodyReach) hpEntry hpot
  obtain ⟨encoded, selector, hookWord⟩ := afterInit_header_effect trace headStack keySlot lo hi
  have aligned := encoded.symm.trans bodyStack
  have targetEq := (List.cons.inj (List.cons.inj aligned).2).1
  have ptrEq := (List.cons.inj (List.cons.inj (List.cons.inj aligned).2).2).1
  subst ptr
  obtain ⟨targetRead, _, headTarget, readWord⟩ := afterInit_target_fromHeader hcode hpc hh hpHead
    (spine_mem_spine_trans headReach bodyReach) hpEntry hpot
  have targetLoaded : targetRead = target := (List.cons.inj (headTarget.symm.trans headStack)).1.trans targetEq
  have hook : body.start.state.memory.wordAt ((head.start.state.memory.wordAt 64).toNat + 0xc4) = target :=
    hookWord.trans (readWord.symm.trans targetLoaded)
  let ptr := head.start.state.memory.wordAt 64
  change ptr.toNat < 2 ^ 64 at hi
  let T := body.start.state.memory.write (ptr + Bytes.toU256 [0xe4]).toNat tick.toBytes
  let N := T.write (ptr + Bytes.toU256 [0x01, 0x04]).toNat price.toBytes
  have keep : N.AgreeOn (ptr.toNat + 32) (ptr.toNat + 0xe4) body.start.state.memory :=
    (initPacket_keeps_later_word T ptr price [0x01, 0x04] hi (by decide) (by decide)).trans
      (initPacket_keeps_later_word _ ptr _ [0xe4] hi (by decide) (by decide))
  have memory : entry.start.state.memory.ByteEq
      ((N.write ptr.toNat (Bytes.toU256 [0x01, 0x04]).toBytes).write 64 free.toBytes) :=
    Memory.byteEq_trans entryMem (Memory.byteEq_write_congr atAlloc _ _)
  exact initPacket_after_alloc_writes .afterInitialize (entryStack.trans passed) lo hi
    memory keep (by decide) selector afterInit_selector hook

end Blanc.Lift.UniswapV4.PoolManager
