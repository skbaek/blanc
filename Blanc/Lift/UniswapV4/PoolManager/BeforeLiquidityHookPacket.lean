import Blanc.Lift.UniswapV4.PoolManager.BeforeLiquidityCopy
import Blanc.Lift.UniswapV4.PoolManager.BeforeLiquidityHeader
import Blanc.Lift.UniswapV4.PoolManager.BeforeLiquidityKey
import Blanc.Lift.UniswapV4.PoolManager.BeforeLiquidityRemoveGuard
import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapHookPacket

/-! # The before-add and before-remove liquidity packets -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem beforeLiquidity_header_inputs {F header : Frame.Run.Node} {add : Bool}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hh : header ∈ Frame.Run.spine F.run) (hp : header.start.pc = beforeLiquidityHeaderPc add)
    (reaches : ReachesHookCall header) :
    ∃ x raw off params len key pid sel tail,
      header.start.state.stack =
        beforeLiquidityHeaderStack add x raw (keyMaskedHook header.start.state.memory)
          off params len key pid sel tail := by
  cases add
  · obtain ⟨off, params, len, key, pid, sel, tail, stack⟩ :=
      beforeRemoveLiquidity_header_inputs hcode hpc hpot hh hp reaches
    exact ⟨0, 0, off, params, len, key, pid, sel, tail, stack⟩
  · exact beforeAddLiquidity_header_inputs hcode hpc hpot hh hp reaches

private theorem beforeLiquidity_header_key {header : Frame.Run.Node} {add : Bool}
    {x raw hook off params len key pid sel : U256} {rest : List U256}
    (watch : MemWatchNode header) (hp : header.start.pc = beforeLiquidityHeaderPc add)
    (stack : header.start.state.stack = beforeLiquidityHeaderStack add x raw hook off params len key pid sel rest) :
    key.toNat = 0xa0 := by
  cases add
  · obtain ⟨word, keyAt, wordNat⟩ := memWatch_const_at watch (idx := 4) (c := 0xa0) fun ptr st checked => by
      rw [hp] at checked
      simp only [beforeLiquidityHeaderPc, Bool.false_eq_true, ite_false, watchPcOk,
        ite_eq_right (by decide : ¬ (0x1f7f : Nat) < 0x0623), Bool.and_eq_true] at checked
      exact checked.2
    rw [stack] at keyAt
    exact (congrArg U256.toNat (show key = word from Option.some.inj keyAt)).trans wordNat
  · obtain ⟨word, keyAt, wordNat⟩ := memWatch_const_at watch (idx := 6) (c := 0xa0) fun ptr st checked => by
      rw [hp] at checked
      simp only [beforeLiquidityHeaderPc, ite_true, watchPcOk,
        ite_eq_right (by decide : ¬ (0x1ef3 : Nat) < 0x0623), Bool.and_eq_true] at checked
      exact checked.2
    rw [stack] at keyAt
    exact (congrArg U256.toNat (show key = word from Option.some.inj keyAt)).trans wordNat

private def beforeLiquidityCallback (add : Bool) : Blanc.V4.HookCallback :=
  if add then .beforeAddLiquidity else .beforeRemoveLiquidity

/-- The actual before-liquidity encoder and allocator establish the helper
packet for either sign of the liquidity change. -/
theorem beforeLiquidity_packet_of_finalizer {F origin entry : Frame.Run.Node} {add : Bool}
    {last startPtr saved data target newPtr : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpEntry : entry.start.pc = 0x3f25)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (encoder : CallOriginCalleeWitness cert [(beforeLiquidityEncoderPc add, 171)] F origin)
    (originStack : origin.start.state.stack = last :: startPtr :: saved :: target :: data :: rest)
    (entryStack : entry.start.state.stack = target :: data :: rest)
    (dataBound : data.toNat + 32 < 2 ^ 63)
    (finalMem : entry.start.state.memory.ByteEq ((origin.start.state.memory.write data.toNat
      ((last - startPtr) + Nat.toU256 (2 ^ 256 - 32)).toBytes).write 64 newPtr.toBytes))
    (entryReach : entry ∈ Frame.Run.spine origin.run) :
    HookPacketAtEntry entry := by
  obtain ⟨call, hc, k, inner, body, site, enter, found, run, steps, _⟩ := encoder
  obtain ⟨hpCall, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp site)
  obtain ⟨e, d, _, _, _, _, popped, _, words, base, _, args, _, _, _, _⟩ := steps
  rw [show cert.prog[171]? = some t_36cb_c171 from rfl, Option.some.injEq] at found
  subst body
  have callStack : call.start.state.stack = d :: (words ++ base) := by
    simpa only [args, List.singleton_append] using popped.stack_eq
  obtain ⟨header, hh, hpHeader, headerRun, callOn⟩ :=
    beforeLiquidity_header_trace hcode hpc hc hpCall enter callStack
  have entryOn := allocatorReturn_mem enter run
  have hookReach : ReachesHookCall header := ⟨entry,
    spine_mem_spine_trans callOn (spine_mem_spine_trans entryOn entryReach), hpEntry⟩
  have watch := memWatch_of_reachesHook hcode hpc hpot hh hookReach
  obtain ⟨lo, hi⟩ := memWatch_ge140 watch (by rw [hpHeader]; cases add <;> decide)
  obtain ⟨x, raw, off, params, len, key, pid, sel, tail, headerArgs⟩ :=
    beforeLiquidity_header_inputs hcode hpc hpot hh hpHeader hookReach
  have keyNat := beforeLiquidity_header_key watch hpHeader headerArgs
  obtain ⟨encoded, headerMem⟩ := beforeLiquidity_header_effect headerRun headerArgs
  obtain ⟨copy, copyOn, copyRun, copyArgs, selector, hookWord⟩ :=
    beforeLiquidityKey_from_encoder run encoded headerMem keyNat lo hi
  have copyPot (z : Frame.Run.Node) (hz : z ∈ Frame.Run.spine copy.run) :
      Machine.memoryPotential z.start.state.machine < 2 ^ 63 :=
    hpot z (spine_mem_spine_trans hc (spine_mem_spine_trans (hookPacketNext_mem enter)
      (spine_mem_spine_trans copyOn hz)))
  obtain ⟨endPtr, returned, copyLo, copyHi, keepCopy⟩ := beforeLiquidityCopy_of_run copyRun copyArgs lo hi copyPot
  have fields := returned.symm.trans originStack
  simp only [List.cons.injEq] at fields
  obtain ⟨sameEnd, samePtr, _, sameTarget, sameData, sameTail⟩ := fields
  have sameStart : startPtr = data := samePtr.symm.trans sameData
  rw [sameStart] at finalMem
  rw [sameData] at lo keepCopy selector hookWord
  rw [sameEnd, sameData] at copyLo
  rw [sameEnd] at copyHi
  let size := (last - data) + Nat.toU256 (2 ^ 256 - 32)
  have stored : entry.start.state.memory.wordAt data.toNat = size := by
    rw [Memory.wordAt_eq_of_byteEq finalMem, Memory.wordAt_write_disjoint, Memory.wordAt_write_self]
    left
    rw [U256.length_toBytes]
    omega
  have sizeNat := hook_packet_size_nat (Nat.le_trans (Nat.add_le_add_left (by decide) _) copyLo) copyHi
  have keepAlloc : entry.start.state.memory.AgreeOn (data.toNat + 32) (data.toNat + 0xe4)
      origin.start.state.memory := Memory.agreeOn_of_byteEq_left finalMem
    (agreeOn_packet_after_alloc_writes _ _ _ size newPtr (by omega))
  have keep := keepAlloc.trans keepCopy
  exact hookPacketAtEntry_of_reads (beforeLiquidityCallback add) target data (beforeLiquidityHelperRet add)
    (off :: params :: len :: key :: pid :: sel :: tail) _
    (by rw [sameTail]; exact entryStack) (by omega)
    (by
      rw [stored]
      change size.toNat = _ at sizeNat
      omega)
    ((Memory.read_eq_of_agreeOn (keep.mono (Nat.le_refl _) (by omega))).trans selector)
    (by cases add <;> decide +kernel)
    (congrArg U256.toAddress ((Memory.wordAt_eq_of_agreeOn (keep.mono (by omega) (by omega))).trans
      (hookWord.trans sameTarget)))

end Blanc.Lift.UniswapV4.PoolManager
