import Blanc.Lift.UniswapV4.PoolManager.AfterSwapCopyFields
import Blanc.Lift.UniswapV4.PoolManager.AfterSwapHeader
import Blanc.Lift.UniswapV4.PoolManager.AfterSwapTarget
import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapCopyCheck
import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapHookPacket
import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapParams
import Blanc.Lift.UniswapV4.PoolManager.SwapPacketCopy

/-! # The afterSwap callback packet -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem afterSwap_header_fromParams {F params helper : Frame.Run.Node}
    {raw dest len off localRet ptr allocRet data target : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hparams : params ∈ Frame.Run.spine F.run) (hpParams : params.start.pc = 0x3c16)
    (hhelper : helper ∈ Frame.Run.spine params.run) (hpHelper : helper.start.pc = 0x3f25)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (stack : params.start.state.stack = raw :: dest :: len :: off :: localRet :: ptr :: allocRet :: data :: target :: rest)
    (hret : allocRet.toNat = 0x3efc) :
    ptr = data ∧ 0x140 ≤ ptr.toNat ∧ ptr.toNat < 2 ^ 64 ∧
      (params.start.state.memory.read (ptr.toNat + 0x20) 4).1 = [0xb4, 0x7b, 0x2f, 0xb1] ∧
      params.start.state.memory.wordAt (ptr.toNat + 0xc4) = target := by
  obtain ⟨jump, hjump, enter, sites, jumpDest, jumpTail, jumpStack, _, kept, _⟩ :=
    jumpIn_3c16_pred hcode hpc hparams hpParams
  have jumpPc : jump.start.pc = 0x3ee0 := by
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at sites
    rcases sites with before | after
    · exfalso
      have retAt : jump.start.state.stack[7]? = some allocRet := by
        rw [jumpStack, ← kept, stack]
        rfl
      have hBefore := packetFinalizer_ret_at hcode hpc hjump
        (i := 7) (expected := 0x3c60) (by rw [before]; rfl) retAt
      omega
    · exact after
  obtain ⟨header, hh, hpHeader, run, reach⟩ :=
    afterSwap_header_trace hcode hpc hjump jumpPc enter jumpStack
  have hookReach : ReachesHookCall header := ⟨helper, spine_mem_spine_trans reach hhelper, hpHelper⟩
  have watch := memWatch_of_reachesHook hcode hpc hpot hh hookReach
  obtain ⟨lower, upper⟩ := memWatch_ge140 watch (by rw [hpHeader]; decide)
  obtain ⟨key, keyAt, keyNat⟩ := memWatch_const_at watch (idx := 3) (c := 0xa0)
    fun pt st checked => by
      rw [hpHeader] at checked
      simp only [watchPcOk, if_neg (by decide : ¬ (0x3e40 : Nat) < 0x0623), Bool.and_eq_true] at checked
      exact checked.2
  obtain ⟨raw', len', off', key', hook, unspec, spec, delta, ret, tail, inputs, masked⟩ :=
    afterSwap_header_inputs hcode hpc hpot hh hpHeader hookReach
  rw [inputs] at keyAt
  have sameKey : key' = key := Option.some.inj keyAt
  obtain ⟨encoded, selector, hookWord⟩ :=
    afterSwap_header_effect run inputs (sameKey.symm ▸ keyNat) lower upper
  have matched := encoded.symm.trans stack
  simp only [List.cons.injEq] at matched
  obtain ⟨_, _, _, _, _, samePtr, _, sameData, sameHook, _⟩ := matched
  rw [samePtr] at lower upper selector hookWord
  exact ⟨samePtr.symm.trans sameData, lower, upper, selector, hookWord.trans (masked.symm.trans sameHook)⟩

/-- The allocator continuation specific to afterSwap carries the actual
selector and key address from the manager's frame spine. -/
theorem afterSwap_packet_of_finalizer {F origin entry : Frame.Run.Node}
    {last ptr allocRet data target ret newPtr : U256} {tail entryTail : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (ho : origin ∈ Frame.Run.spine F.run) (hpOrigin : origin.start.pc = 0x38ef)
    (hpEntry : entry.start.pc = 0x3f25)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (originStack : origin.start.state.stack = last :: ptr :: allocRet :: data :: target :: tail)
    (hret : allocRet.toNat = 0x3efc)
    (entryStack : entry.start.state.stack = target :: data :: ret :: entryTail)
    (dataBound : data.toNat + 32 < 2 ^ 63)
    (finalMem : entry.start.state.memory.ByteEq ((origin.start.state.memory.write data.toNat
      ((last - ptr) + Nat.toU256 (2 ^ 256 - 32)).toBytes).write 64 newPtr.toBytes))
    (entryReach : entry ∈ Frame.Run.spine origin.run) :
    HookPacketAtEntry entry := by
  obtain ⟨copy, hcopy, hpCopy, dest, off, len, dst, localRet, copyStack, copyExtent, lastBound,
    copyMem, originReach, inner, enter⟩ :=
    afterSwap_copy_return hcode hpc ho hpOrigin originStack hret hpot
  obtain ⟨copyHead, hCopyHead, hpCopyHead, copyHeadStack, copyDst, copyReach, delta, tailWrites⟩ :=
    afterSwap_copy_tail_fields hcode hpc hcopy hpCopy enter copyStack
  obtain ⟨params, hparams, hpParams, paramsReach, raw, paramRet, a, b, c, paramsStack, paramMem⟩ :=
    swap_params_fromHead hcode hpc hCopyHead (.inr hpCopyHead) copyHeadStack
  have wholeReach := spine_mem_spine_trans paramsReach
    (spine_mem_spine_trans copyReach (spine_mem_spine_trans originReach entryReach))
  obtain ⟨samePtr, ptrLo, ptrHi, selector, targetWord⟩ :=
    afterSwap_header_fromParams hcode hpc hparams hpParams wholeReach hpEntry hpot paramsStack hret
  subst ptr
  have offset (bs : Bytes) (bound : bs.toU256.toNat < 0x200) :
      (data + bs.toU256).toNat = data.toNat + bs.toU256.toNat := by
    rw [WordBits.toNat_add_lt, Nat.mod_eq_of_lt (by omega)]
  have dstNat : dst.toNat = data.toNat + 0x184 := by
    rw [copyDst, offset _ (by decide)]
    rfl
  have sizeBound := hook_packet_size_nat (data := data) (last := last) (by rw [dstNat] at copyExtent; omega) lastBound
  let size := (last - data) + Nat.toU256 (2 ^ 256 - 32)
  have storedSize : entry.start.state.memory.wordAt data.toNat = size := by
    rw [Memory.wordAt_eq_of_byteEq finalMem, Memory.wordAt_write_disjoint, Memory.wordAt_write_self]
    left
    rw [U256.length_toBytes]
    omega
  have keepAlloc : entry.start.state.memory.AgreeOn (data.toNat + 32) (data.toNat + 0xe4)
      origin.start.state.memory := Memory.agreeOn_of_byteEq_left finalMem
    (agreeOn_packet_after_alloc_writes _ _ _ size newPtr (by omega))
  have keepCopy := copyMem.mono (show 0 ≤ data.toNat + 32 by omega)
    (show data.toNat + 0xe4 ≤ dst.toNat by rw [dstNat]; omega)
  have keepTail : copy.start.state.memory.AgreeOn (data.toNat + 32) (data.toNat + 0xe4)
      copyHead.start.state.memory := by
    apply Memory.agreeOn_of_byteEq_left tailWrites
    apply Memory.AgreeOn.trans (Memory.agreeOn_write_of_ge _ _ _ _ _ ?_)
    · apply Memory.agreeOn_write_of_ge
      rw [offset _ (by decide), show (Bytes.toU256 [0x01, 0x44]).toNat = 0x144 by decide]
      omega
    · rw [offset _ (by decide), show (Bytes.toU256 [0x01, 0x64]).toNat = 0x164 by decide]
      omega
  have keep := keepAlloc.trans (keepCopy.trans (keepTail.trans (swap_param_prefix ptrHi paramMem)))
  apply hookPacketAtEntry_of_reads .afterSwap target data ret entryTail [0xb4, 0x7b, 0x2f, 0xb1]
    entryStack (by omega)
  · rw [storedSize]
    change size.toNat = _ at sizeBound
    rw [dstNat] at copyExtent
    omega
  · exact (Memory.read_eq_of_agreeOn (keep.mono (Nat.le_refl _) (by omega))).trans selector
  · decide +kernel
  · exact congrArg U256.toAddress
      ((Memory.wordAt_eq_of_agreeOn (keep.mono (by omega) (by omega))).trans targetWord)

end Blanc.Lift.UniswapV4.PoolManager
