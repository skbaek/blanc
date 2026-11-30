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

end Blanc.Lift.UniswapV4.PoolManager
