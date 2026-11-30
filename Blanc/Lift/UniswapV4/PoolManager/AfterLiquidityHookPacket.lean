import Blanc.Lift.UniswapV4.PoolManager.AfterLiquidityTarget
import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapHookPacket

/-! # The after-add and after-remove liquidity packets -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem afterLiquidity_header_key {header : Frame.Run.Node} {add : Bool}
    {hook key params delta fees off len ret : U256} {rest : List U256}
    (watch : MemWatchNode header) (hp : header.start.pc = afterLiquidityHeaderPc add)
    (stack : header.start.state.stack = afterLiquidityHeaderStack add hook key params delta fees off len ret rest) :
    key.toNat = 0xa0 := by
  cases add
  · obtain ⟨w, atKey, value⟩ := memWatch_const_at watch (idx := 3) (c := 0xa0) fun ptr st checked => by
      rw [hp] at checked
      simp only [afterLiquidityHeaderPc, Bool.false_eq_true, if_false, watchPcOk,
        if_neg (by decide : ¬ (0x3953 : Nat) < 0x0623), Bool.and_eq_true] at checked
      exact checked.2
    rw [stack] at atKey
    exact congrArg U256.toNat (show key = w from Option.some.inj atKey) |>.trans value
  · obtain ⟨w, atKey, value⟩ := memWatch_const_at watch (idx := 4) (c := 0xa0) fun ptr st checked => by
      rw [hp] at checked
      simp only [afterLiquidityHeaderPc, if_true, watchPcOk,
        if_neg (by decide : ¬ (0x38a2 : Nat) < 0x0623), Bool.and_eq_true] at checked
      exact checked.2
    rw [stack] at atKey
    exact congrArg U256.toNat (show key = w from Option.some.inj atKey) |>.trans value

private theorem afterLiquidity_header_bound {header : Frame.Run.Node} {add : Bool}
    (watch : MemWatchNode header) (hp : header.start.pc = afterLiquidityHeaderPc add) :
    0x140 ≤ (header.start.state.memory.wordAt 64).toNat ∧
      (header.start.state.memory.wordAt 64).toNat < 2 ^ 64 := by
  apply memWatch_ge140 watch
  rw [hp]
  cases add <;> decide

private def afterLiquidityCallback (add : Bool) : Blanc.V4.HookCallback :=
  if add then .afterAddLiquidity else .afterRemoveLiquidity

/-- Both after-liquidity allocator continuations carry the matching callback
selector and the original target word. -/
theorem afterLiquidity_packet_of_finalizer {F origin entry : Frame.Run.Node} {add : Bool}
    {last ptr allocRet data target ret newPtr : U256} {tail entryTail : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (ho : origin ∈ Frame.Run.spine F.run) (hpOrigin : origin.start.pc = 0x38ef)
    (hpEntry : entry.start.pc = 0x3f25)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (originStack : origin.start.state.stack = last :: ptr :: allocRet :: data :: target :: tail)
    (hret : allocRet.toNat = afterLiquidityAllocatorRet add)
    (entryStack : entry.start.state.stack = target :: data :: ret :: entryTail)
    (dataBound : data.toNat + 32 < 2 ^ 63)
    (finalMem : entry.start.state.memory.ByteEq ((origin.start.state.memory.write data.toNat
      ((last - ptr) + Nat.toU256 (2 ^ 256 - 32)).toBytes).write 64 newPtr.toBytes))
    (entryReach : entry ∈ Frame.Run.spine origin.run) :
    HookPacketAtEntry entry := by
  obtain ⟨call, hc, hpCall, inner, innerOn, enter, run, dest, dst, caller, key, params, delta, fees,
    off, len, localRet, callStack, args, _, originOn⟩ :=
    afterLiquidity_encoder_of_finalizer hcode hpc ho hpOrigin originStack hret
  obtain ⟨header, hh, hpHeader, headerRun, _, callOn⟩ :=
    afterLiquidity_header_trace hcode hpc hc hpCall enter callStack
  have helperReach : ReachesHookCall header := ⟨entry,
    spine_mem_spine_trans callOn (spine_mem_spine_trans originOn entryReach), hpEntry⟩
  have watch := memWatch_of_reachesHook hcode hpc hpot hh helperReach
  obtain ⟨lower, upper⟩ := afterLiquidity_header_bound watch hpHeader
  obtain ⟨hook, rawKey, rawParams, rawDelta, rawFees, rawOff, rawLen, rawRet, rest, headerArgs, targetEq⟩ :=
    afterLiquidity_header_inputs hcode hpc hpot hh hpHeader helperReach
  have keyValue := afterLiquidity_header_key watch hpHeader headerArgs
  obtain ⟨encoded, headerBytes⟩ := afterLiquidity_header_effect headerRun headerArgs
  have fields := encoded.symm.trans args
  simp only [List.cons.injEq] at fields
  obtain ⟨sameDst, _, sameKey, _, _, _, _, _, _, samePtr, _, sameData, sameTarget, _⟩ := fields
  rw [samePtr] at lower upper
  have dataEq : ptr = data := samePtr.symm.trans sameData
  rw [dataEq] at originStack args finalMem lower upper
  have keyNat : key.toNat = 0xa0 := (congrArg U256.toNat sameKey).symm.trans keyValue
  let M := header.start.state.memory
  let sel := Bytes.toU256 (afterLiquiditySelectorBytes add ++ List.replicate 28 0)
  have headerPtr : M.wordAt 64 = data := sameData
  have addr (raw : Bytes) (small : raw.toU256.toNat ≤ 36) :
      (data + raw.toU256).toNat = data.toNat + raw.toU256.toNat := by
    rw [WordBits.toNat_add_lt, Nat.mod_eq_of_lt (by omega)]
  have dstNat : dst.toNat = data.toNat + 36 := by
    rw [← sameDst, headerPtr, addr _ (by decide)]
    rfl
  have mem : inner.start.state.memory.ByteEq (M.write (data.toNat + 32) sel.toBytes) := by
    rw [headerPtr, addr _ (by decide)] at headerBytes
    exact headerBytes
  have lenBound := c198_copy_length run args (fun z hz =>
    hpot z (spine_mem_spine_trans hc (spine_mem_spine_trans innerOn hz)))
  have semantics := run.toRunP (ex := .reverted [] inner.start.state) (VisitOf.self inner.run)
    (fun h => by cases h)
  obtain ⟨endPtr, returnStack, lo, hi, kept, _, _, _, _, _, hookWord, _, _⟩ :=
    c198_words_spec semantics args mem rfl (by rw [dstNat]; omega) (by rw [dstNat, keyNat]; omega)
  have sameEnd := (List.cons.inj (returnStack.symm.trans originStack)).1
  rw [sameEnd, dstNat] at lo hi
  rw [dstNat] at kept
  rw [dstNat, keyNat] at hookWord
  change origin.start.state.memory.wordAt (data.toNat + 36 + 0xa0) =
    ((M.write (data.toNat + 32) sel.toBytes).wordAt 0x120).and _ at hookWord
  rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega))] at hookWord
  have exactHook : origin.start.state.memory.wordAt (data.toNat + 0xc4) = target :=
    hookWord.trans (targetEq.symm.trans sameTarget)
  let size := (last - data) + Nat.toU256 (2 ^ 256 - 32)
  have stored : entry.start.state.memory.wordAt data.toNat = size := by
    rw [Memory.wordAt_eq_of_byteEq finalMem, Memory.wordAt_write_disjoint, Memory.wordAt_write_self]
    left
    rw [U256.length_toBytes]
    omega
  have sizeBound := swap_packet_size_nat (data := data) (last := last) (by omega) (by omega)
  have keepAlloc : entry.start.state.memory.AgreeOn (data.toNat + 32) (data.toNat + 0xe4)
      origin.start.state.memory := Memory.agreeOn_of_byteEq_left finalMem
    (agreeOn_packet_after_alloc_writes _ _ _ size newPtr (by omega))
  have keepSel : entry.start.state.memory.AgreeOn (data.toNat + 32) (data.toNat + 36)
      (M.write (data.toNat + 32) sel.toBytes) :=
    (keepAlloc.mono (Nat.le_refl _) (by omega)).trans (fun i _ hi => kept i hi)
  apply hookPacketAtEntry_of_words (afterLiquidityCallback add) target data ret sel target
    entryTail entryStack (by omega)
  · rw [stored]
    change size.toNat = _ at sizeBound
    omega
  · exact keepSel
  · cases add <;> decide +kernel
  · exact (Memory.wordAt_eq_of_agreeOn (keepAlloc.mono (by omega) (by omega))).trans exactHook
  · rfl

end Blanc.Lift.UniswapV4.PoolManager
