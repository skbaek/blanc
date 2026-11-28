import Blanc.Lift.UniswapV4.PoolManager.SwapBitmapWords

/-!
# Slice 3 (`swap`): `noWorldWriteMask` and world-carrying call stepping

`noWorldWriteMask` marks the swap's arithmetic callees (checked by the kernel against
`Blanc.Lift.entriesNoWorldWrite`), and `cpsW_callNext` crosses a call of one of them with the
world carried; the generic checker and `cpsW_jump` live in `Blanc.Lift.Store`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

variable [origin : SpineOrigin]

/-- The entries of the swap allocator, hook reply decoder, fee check and iteration callees, closed under their own calls: every
returning path keeps the world. -/
def noWorldWriteEntries : List Nat :=
  [54, 55, 56, 57, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 118, 119,
   120, 121, 124, 151, 153, 158, 160, 161, 164, 172, 173, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 187,
   191, 192, 195, 201]

def noWorldWriteMask : List Bool :=
  maskOfList cert.prog.length noWorldWriteEntries

theorem entriesNoWorldWrite_ok : entriesNoWorldWrite cert.prog noWorldWriteMask = true := by
  decide +kernel

/-- A call of an entry that keeps the world (`noWorldWriteMask`), crossed with the world carried. -/
theorem cpsW_callNext {nd : Frame.Run.Node} {kIdx : Nat} {f : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop}
    {Qk : Frame.Run.Node → Frame.Run.Node → Prop} {ctx : CallContext}
    {d : U256} {rest : List U256} {mem : Memory} {W : Jaune.World}
    (hmk : noWorldWriteMask.getD kIdx false = true)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (hcallee : ∀ nx g endK, cert.prog[kIdx]? = some g → SFunc.RunSpine cert nx g endK →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P (Qk nx) nx endK)
    (hcont : ∀ nx mid e, cert.entries[kIdx]? = some e →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      mid.start.context = ctx → Qk nx mid → mid.start.state.world = W →
      SFunc.RunSpine cert mid f endN → SpineSegAt P Q mid endN) :
    SpineSegAt P Q nd endN := by
  apply SpineSegAt.of_at
  intro ha
  cases hs with
  | callHalt d' hg hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hs1 : _ := (List.cons.inj hpb).2.symm
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    have hc := hcallee _ _ none hg hs' hc' hs1 hm1
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn
      ⟨fun _ => hc.1 (fun _ h => by cases h), fun _ h => by cases h⟩
  | @callRet _ _ mid _ e _ _ _ d' he hg hop hpn pb hs1 hstk hs2 =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hst1 : _ := (List.cons.inj hpb).2.symm
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    have hc := hcallee _ _ (some mid) hg hs1 hc' hst1 hm1
    have hstk' : ∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length := by
      rw [hst1] at hstk
      exact hstk
    have hmctx := hs1.end_context.1.trans hc'
    have hmw : mid.start.state.world = W :=
      ((hs1.world_eq_of_entry entriesNoWorldWrite_ok hmk hg).trans (PopBurn.world_eq pb)).trans hw
    have hres := SpineSegAt.run (hcont _ mid e he hc' hst1 hm1 hstk' hmctx (hc.2 _ rfl) hmw hs2)
      (hs1.returnAt (ha.next hpn))
    refine spineSeg_step_non_sstore hop (by intro h; cases h) hpn ⟨fun hend => ?_, hres.2⟩
    exact hc.1 (fun m hm => by obtain ⟨rfl⟩ := Option.some.inj hm; exact hres.1 hend)


end Blanc.Lift.UniswapV4.PoolManager
