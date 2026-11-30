import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapHookPacket
import Blanc.Lift.UniswapV4.PoolManager.DonateHookCopy
import Blanc.Lift.UniswapV4.PoolManager.DonateHookTarget

/-! # The after-donate and after-donate hook packets -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem donateHeader_inputs {F header : Frame.Run.Node} {after : Bool}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hh : header ∈ Frame.Run.spine F.run) (hp : header.start.pc = donateHeaderPc after)
    (reaches : ReachesHookCall header) (watch : MemWatchNode header) :
    ∃ key off len a0 a1 extra rest,
      header.start.state.stack = donateHeaderStack after
        ((header.start.state.memory.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)))
        key off len a0 a1 extra rest ∧ key.toNat = 0xa0 := by
  have target := donateHeader_target hcode hpc hpot hh hp reaches
  have count := directHookGuard_stackDepth hcode hpc hh
  rw [hp] at count
  cases after
  · change 7 ≤ header.start.state.stack.length at count
    obtain ⟨key, atKey, keyNat⟩ := memWatch_const_at watch (idx := 2) (c := 0xa0)
      fun ptr st checked => by
        rw [hp] at checked
        simp only [donateHeaderPc, Bool.false_eq_true, ite_false, watchPcOk,
          ite_eq_right (by decide : ¬ (0x2951 : Nat) < 0x0623), Bool.and_eq_true] at checked
        exact checked.2.2
    generalize words : header.start.state.stack = raw at count atKey target
    rcases raw with _ | ⟨hook, _ | ⟨extra, _ | ⟨w, _ | ⟨off, _ | ⟨a1, _ | ⟨a0, _ |
      ⟨len, rest⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at count <;> try omega
    have hookEq := Option.some.inj target
    have keyEq : w = key := Option.some.inj atKey
    exact ⟨key, off, len, a0, a1, extra, rest, by rw [hookEq, keyEq]; rfl, keyNat⟩
  · change 8 ≤ header.start.state.stack.length at count
    obtain ⟨key, atKey, keyNat⟩ := memWatch_const_at watch (idx := 1) (c := 0xa0)
      fun ptr st checked => by
        rw [hp] at checked
        simp only [donateHeaderPc, ite_true, watchPcOk,
          ite_eq_right (by decide : ¬ (0x28a5 : Nat) < 0x0623), Bool.and_eq_true] at checked
        exact checked.2.1
    obtain ⟨offset, atOffset, offsetNat⟩ := memWatch_const_at watch (idx := 7) (c := 32)
      fun ptr st checked => by
        rw [hp] at checked
        simp only [donateHeaderPc, ite_true, watchPcOk,
          ite_eq_right (by decide : ¬ (0x28a5 : Nat) < 0x0623), Bool.and_eq_true] at checked
        exact checked.2.2
    generalize words : header.start.state.stack = raw at count atKey atOffset target
    rcases raw with _ | ⟨a1, _ | ⟨w, _ | ⟨off, _ | ⟨hook, _ | ⟨a0, _ | ⟨len, _ | ⟨extra, _ |
      ⟨rel, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at count <;> try omega
    have hookEq := Option.some.inj target
    have keyEq : w = key := Option.some.inj atKey
    have relEq : rel = Bytes.toU256 [32] :=
      (Option.some.inj atOffset).trans (U256.toNat_inj _ _ (offsetNat.trans (by decide)))
    exact ⟨key, off, len, a0, a1, extra, rest, by rw [hookEq, keyEq, relEq]; rfl, keyNat⟩

/-- The donate packet's ABI length word: the copy ends at least `0x144` bytes past the packet. -/
private theorem donate_packet_size_nat {data last : U256}
    (lo : data.toNat + 0x144 ≤ last.toNat) (hi : last.toNat < 2 ^ 101 + 64) :
    ((last - data) + Nat.toU256 (2 ^ 256 - 32)).toNat = last.toNat - (data.toNat + 32) := by
  rw [WordBits.toNat_add_lt, U256.toNat_sub_eq_of_le _ _
      (U256.le_iff_toNat_le_toNat.mpr (show data.toNat ≤ last.toNat by omega)),
    U256.toNat_toU256_of_lt (by decide),
    show last.toNat - data.toNat + (2 ^ 256 - 32) = last.toNat - (data.toNat + 32) + 2 ^ 256 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The `0x28e5` route tests `AFTER_DONATE_FLAG` (`0x10`) and writes selector `0xe1b4af69`;
the `0x2993` route tests `BEFORE_DONATE_FLAG` (`0x20`) and writes `0xb6a8b0fa`. -/
private def donateCallback (after : Bool) : Blanc.V4.HookCallback :=
  if after then .afterDonate else .beforeDonate

/-- The actual donate encoder and the direct-route allocator return produce
the matching helper packet for either direction. -/
theorem donate_packet_of_finalizer {F origin entry : Frame.Run.Node} {after : Bool}
    {last startPtr saved data target newPtr : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpEntry : entry.start.pc = 0x3f25)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (encoder : CallOriginCalleeWitness cert [(donateEncoderPc after, 137)] F origin)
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
  rw [show cert.prog[137]? = some t_35bc_c137 from rfl, Option.some.injEq] at found
  subst body
  have callStack : call.start.state.stack = d :: (words ++ base) := by
    simpa only [args, List.singleton_append] using popped.stack_eq
  obtain ⟨header, hh, hpHeader, headerRun, _, callOn⟩ :=
    donateHeader_trace hcode hpc hc hpCall enter callStack
  have entryOn := allocatorReturn_mem enter run
  have hookReach : ReachesHookCall header := ⟨entry,
    spine_mem_spine_trans callOn (spine_mem_spine_trans entryOn entryReach), hpEntry⟩
  have watch := memWatch_of_reachesHook hcode hpc hpot hh hookReach
  obtain ⟨lo, hi⟩ := memWatch_ge140 watch (by rw [hpHeader]; cases after <;> decide)
  obtain ⟨key, off, len, a0, a1, extra, tail, headerArgs, keyNat⟩ :=
    donateHeader_inputs hcode hpc hpot hh hpHeader hookReach watch
  obtain ⟨encoded, headerMem⟩ := donateHeader_effect headerRun headerArgs
  obtain ⟨copy, back, copyOn, copyRun, returnRun, copyArgs, selector, hookWord⟩ :=
    donateKey_from_encoder run encoded headerMem keyNat lo hi
  have copyPot (z : Frame.Run.Node) (hz : z ∈ Frame.Run.spine copy.run) :
      Machine.memoryPotential z.start.state.machine < 2 ^ 63 :=
    hpot z (spine_mem_spine_trans hc (spine_mem_spine_trans (hookPacketNext_mem enter)
      (spine_mem_spine_trans copyOn hz)))
  obtain ⟨endPtr, returned, copyLo, copyHi, keepCopy⟩ :=
    donateCopy_of_run copyRun returnRun copyArgs hi copyPot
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
  have sizeNat := donate_packet_size_nat copyLo copyHi
  have keepAlloc : entry.start.state.memory.AgreeOn (data.toNat + 32) (data.toNat + 0xe4)
      origin.start.state.memory := Memory.agreeOn_of_byteEq_left finalMem
    (agreeOn_packet_after_alloc_writes _ _ _ size newPtr (by omega))
  have keep := keepAlloc.trans keepCopy
  exact hookPacketAtEntry_of_reads (donateCallback after) target data (donateHelperRet after)
    (donateHelperTail after key off len a0 a1 extra tail) _
    (by rw [sameTail]; exact entryStack) (by omega)
    (by
      rw [stored]
      change size.toNat = _ at sizeNat
      omega)
    ((Memory.read_eq_of_agreeOn (keep.mono (Nat.le_refl _) (by omega))).trans selector)
    (by cases after <;> decide +kernel)
    (congrArg U256.toAddress ((Memory.wordAt_eq_of_agreeOn (keep.mono (by omega) (by omega))).trans
      (hookWord.trans sameTarget)))

end Blanc.Lift.UniswapV4.PoolManager
