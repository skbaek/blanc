import Blanc.Lift.CallOrigin
import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers

/-! # Concrete return from the PoolManager packet allocator -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- A checked continuation of c138 follows the exact packet allocator run.
The returned caller stack is preserved and only the free pointer is written. -/
theorem hookAllocator_of_return {F x : Frame.Run.Node} {returnPc : Nat}
    {sites : List (Nat × Nat)}
    (origin : CallOriginClosed cert returnPc sites allEntries)
    (allocatorOnly : ∀ p ∈ sites, p.2 = 138)
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = returnPc) :
    ∃ call ∈ Frame.Run.spine F.run, (call.start.pc, 138) ∈ sites ∧
      ∃ (ptr size ret dest : U256) (rest : List U256),
        call.start.state.stack = dest :: ptr :: size :: ret :: rest ∧
        ret.toNat = returnPc ∧ x.start.state.stack = rest ∧
        ∃ newPtr : U256, x.start.state.memory.ByteEq (call.start.state.memory.write 64 newPtr.toBytes) ∧
          ptr.toNat ≤ newPtr.toNat ∧ newPtr.toNat < 2 ^ 64 ∧ x ∈ Frame.Run.spine call.run := by
  obtain ⟨call, hcall, k, sub, g, hsite, hpn, hg, hrun,
    ⟨e, dest, he, _, _, _, hpop, ret, words, base, hret, hstack, hmatch, -⟩, _⟩ :=
      spine_callNext_origin_callee cert_check origin (by decide) hcode hpc hx hxp
  have hk : k = 138 := allocatorOnly _ hsite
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
  refine ⟨call, hcall, hsite, ptr, size, ret, dest, base, hcallStack,
    hret.symm.trans hxp, hxStack, _, ?_, hlow, hhigh, ?_⟩
  · rw [← hpop.memory_eq]
    exact hxMem
  · have hstart : (⟨some call⟩ : SpineOrigin).At call := by
      intro root hroot
      cases Option.some.inj hroot
      exact List.suffix_rfl
    exact ((hrun.returnAt (hstart.next hpn)) call rfl).subset (spine_self_mem x)

end Blanc.Lift.UniswapV4.PoolManager
