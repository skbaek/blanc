import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapCopyCheck
import Blanc.Lift.UniswapV4.PoolManager.HookPacketOrigin
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRead

/-! # The two swap calldata-copy returns -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- The return of an observed internal call lies on the caller’s spine. -/
theorem allocatorReturn_mem {nd nx last : Frame.Run.Node} {f : SFunc}
    (hpn : nd.parentNext = some nx) (hrun : SFunc.RunSpine cert nx f (some last)) :
    last ∈ Frame.Run.spine nd.run := by
  have hs : (⟨some nd⟩ : SpineOrigin).At nd := by
    intro root hroot
    cases Option.some.inj hroot
    exact List.suffix_rfl
  exact ((hrun.returnAt (hs.next hpn)) nd rfl).subset (spine_self_mem last)

theorem packetFinalizer_ret_at {F x : Frame.Run.Node} {i expected : Nat} {ret : U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hslot : packetFinalizerReturnSlot x.start.pc = some (i, expected))
    (hget : x.start.state.stack[i]? = some ret) : ret.toNat = expected := by
  obtain ⟨a, ρ, words, base, hcheck, hstack, hmatch⟩ :=
    frame_spine_scan cert_check packetFinalizerReturn_closed (by decide) hcode hpc x hx
  simp only [packetFinalizerReturnOk, hslot] at hcheck
  cases ha : a[i]? with
  | none => rw [ha] at hcheck; cases hcheck
  | some v =>
    rw [ha] at hcheck
    cases v with
    | ret | unk | nonzero => cases hcheck
    | const saved =>
      obtain ⟨w, hw, hmatchw⟩ := forall₂_getElem? hmatch ha
      have hi : i < words.length := (List.getElem?_eq_some_iff.mp hw).1
      rw [hstack, List.getElem?_append_left hi, hw, Option.some.injEq] at hget
      change w = saved at hmatchw
      rw [← hget, hmatchw]
      exact beq_iff_eq.mp hcheck

/-- Read the original allocator return from behind the callee frame and packet pointer. -/
theorem callerFinalizerWord {call sub : Frame.Run.Node} {dest ptr ret : U256}
    {frame rest : List U256} (hpop : PopBurn [dest] call.start.state sub.start.state)
    (hs : sub.start.state.stack = frame ++ ptr :: ret :: rest) :
    call.start.state.stack[frame.length + 2]? = some ret := by
  rw [hpop.stack_eq, List.singleton_append, List.getElem?_cons_succ, hs,
    List.getElem?_append_right (by omega), show frame.length + 1 - frame.length = 1 by omega]
  rfl

/-- Stack frame lengths for the two callees of the shared packet finalizer. -/
theorem finalizerCallee_meta {k : Nat} {e : Entry} (hk : k = 44 ∨ k = 198)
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

private inductive SwapPacketCopyPhase
  | before | after

private def SwapPacketCopyPhase.site : SwapPacketCopyPhase → Nat
  | .before => 0x3c5f
  | .after => 0x3efb

private def SwapPacketCopyPhase.continuation : SwapPacketCopyPhase → Nat
  | .before => 0x3c60
  | .after => 0x3efc

private theorem swapPacket_copy_return {F origin : Frame.Run.Node} {endPtr startPtr allocRet : U256}
    {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hOrigin : origin ∈ Frame.Run.spine F.run) (hOriginPc : origin.start.pc = 0x38ef)
    (originStack : origin.start.state.stack = endPtr :: startPtr :: allocRet :: rest)
    (stage : SwapPacketCopyPhase) (hret : allocRet.toNat = stage.continuation)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∃ call ∈ Frame.Run.spine F.run, call.start.pc = stage.site ∧
      ∃ (dest off len dst localRet : U256),
        call.start.state.stack = dest :: off :: len :: dst :: localRet :: startPtr :: allocRet :: rest ∧
        dst.toNat ≤ endPtr.toNat ∧ endPtr.toNat < 2 ^ 101 + 64 ∧
        origin.start.state.memory.AgreeOn 0 dst.toNat call.start.state.memory ∧
        origin ∈ Frame.Run.spine call.run ∧ ∃ inner, call.parentNext = some inner := by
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
  have hgood : call.start.pc = stage.site ∧ k = 44 := by
    rcases hsite with h | h | h | h
    · obtain ⟨hp, hk⟩ := Prod.mk.inj h
      rw [hk, if_pos rfl] at hget
      have tagged := packetFinalizer_ret_at hcode hpc hcall
        (i := 6) (expected := 0x3c60) (by rw [hp]; rfl) hget
      cases stage with
      | before => exact ⟨hp, hk⟩
      | after =>
        simp only [SwapPacketCopyPhase.continuation] at hret
        omega
    · obtain ⟨hp, hk⟩ := Prod.mk.inj h
      rw [hk, if_pos rfl] at hget
      have tagged := packetFinalizer_ret_at hcode hpc hcall
        (i := 6) (expected := 0x3efc) (by rw [hp]; rfl) hget
      cases stage with
      | before =>
        simp only [SwapPacketCopyPhase.continuation] at hret
        omega
      | after => exact ⟨hp, hk⟩
    · obtain ⟨hp, hk⟩ := Prod.mk.inj h
      rw [hk, if_neg (by decide : 198 ≠ 44)] at hget
      have tagged := packetFinalizer_ret_at hcode hpc hcall
        (i := 11) (expected := 0x391b) (by rw [hp]; rfl) hget
      cases stage <;> simp only [SwapPacketCopyPhase.continuation] at hret <;> omega
    · obtain ⟨hp, hk⟩ := Prod.mk.inj h
      rw [hk, if_neg (by decide : 198 ≠ 44)] at hget
      have tagged := packetFinalizer_ret_at hcode hpc hcall
        (i := 11) (expected := 0x39a0) (by rw [hp]; rfl) hget
      cases stage <;> simp only [SwapPacketCopyPhase.continuation] at hret <;> omega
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
  refine ⟨call, hcall, hcallPc, dest, off, len, dst, saved, ?_, hlo, ?_, ?_, allocatorReturn_mem hpn hrun, sub, hpn⟩
  · rw [hpop.stack_eq, calleeStack, List.singleton_append]
    rfl
  · omega
  · rw [← hpop.memory_eq]
    exact hbytes

/-- The actual beforeSwap copy and its preserved prefix. -/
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
  obtain ⟨call, hc, hp, dest, off, len, dst, ret, stk, lo, hi, bytes, reach, _⟩ :=
    swapPacket_copy_return hcode hpc hOrigin hOriginPc originStack .before hret hpot
  exact ⟨call, hc, hp, dest, off, len, dst, ret, stk, lo, hi, bytes, reach⟩

/-- The actual afterSwap copy and its preserved prefix. -/
theorem afterSwap_copy_return {F origin : Frame.Run.Node} {endPtr startPtr allocRet : U256}
    {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hOrigin : origin ∈ Frame.Run.spine F.run) (hOriginPc : origin.start.pc = 0x38ef)
    (originStack : origin.start.state.stack = endPtr :: startPtr :: allocRet :: rest)
    (hret : allocRet.toNat = 0x3efc)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∃ call ∈ Frame.Run.spine F.run, call.start.pc = 0x3efb ∧
      ∃ (dest off len dst localRet : U256),
        call.start.state.stack = dest :: off :: len :: dst :: localRet :: startPtr :: allocRet :: rest ∧
        dst.toNat ≤ endPtr.toNat ∧ endPtr.toNat < 2 ^ 101 + 64 ∧
        origin.start.state.memory.AgreeOn 0 dst.toNat call.start.state.memory ∧
        origin ∈ Frame.Run.spine call.run ∧ ∃ inner, call.parentNext = some inner :=
  swapPacket_copy_return hcode hpc hOrigin hOriginPc originStack .after hret hpot

end Blanc.Lift.UniswapV4.PoolManager
