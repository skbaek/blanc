import Blanc.Lift.UniswapV4.PoolManager.PacketAllocatorWalk
import Blanc.Lift.UniswapV4.PoolManager.PacketFinalizerWalk

/-! # From the bytes encoder return to the beforeSwap hook helper -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- Between the encoder's return and the hook helper, the manager writes the
packet's size and advances the free-memory pointer. The stack remembers the
same packet pointer and hook address across both writes. -/
theorem beforeSwap_helper_fromEncoderReturn {F caller entry : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hc : caller ∈ Frame.Run.spine F.run) (hcaller : caller.start.pc = 0x3c65)
    (hentry : caller.parentNext = some entry) :
    ∃ encoded ∈ Frame.Run.spine F.run, encoded.start.pc = 0x38ef ∧
      ∃ (finish base allocRet data hookRet target : U256) (rest : List U256),
        encoded.start.state.stack = finish :: base :: allocRet :: data :: hookRet :: target :: rest ∧
        allocRet.toNat = 0x3c60 ∧
        entry.start.state.stack = target :: data :: hookRet :: target :: rest ∧
        entry.start.state.memory =
          (encoded.start.state.memory.write data.toNat
            (finish - base + Nat.toU256 (2 ^ 256 - 32)).toBytes).write 64
            (data + ((finish - base + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32))).toBytes := by
  obtain ⟨allocation, _, _, finalizer, finMem, finNext, finPc, ptr, size, allocRet, data, hookRet,
      target, rest, allocStack, returnPc, entryStack, forwarded⟩ :=
    beforeSwap_helper_fromAllocation hcode hpc hc hcaller hentry
  obtain ⟨encoded, encMem, encPc, finish, base, ret, writtenPtr, after, encodedStack, transferred, written⟩ :=
    packetFinalizer_allocation hcode hpc finMem finPc finNext
  obtain ⟨pointerEq, args⟩ := List.cons.inj (transferred.symm.trans allocStack)
  obtain ⟨sizeEq, args⟩ := List.cons.inj args
  obtain ⟨retEq, args⟩ := List.cons.inj args
  obtain ⟨dataEq, restEq⟩ := List.cons.inj args
  subst ptr size allocRet data after
  refine ⟨encoded, encMem, encPc, finish, base, ret, writtenPtr, hookRet, target, rest,
    encodedStack, returnPc, entryStack, ?_⟩
  rw [forwarded, written]

end Blanc.Lift.UniswapV4.PoolManager
