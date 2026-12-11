import Blanc.Lift.SpineEnds
import Blanc.Lift.UniswapV4.PositionManager.Permit2Chains

/-! # `Ends` across a region that finishes nothing

Contract-neutral in content (any certificate); it sits here for `Permit2.runSpine_end_mem`, which
puts a certified run's local return on the spine of its first node. A region whose tree has no
finishing leaf (`SFunc.noFinish`, calls allowed) passes `Ends` back from its return
(`Ends.of_tree`): a finished frame's finishing node, if it lies on the region's spine, lies on the
return's. An internal helper with no finishing leaf is crossed to its return the same way
(`Ends.call`), the stack below the helper's frame kept.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

section

variable {F : Frame.Run.Node} {Q : Prop}

/-- **`Ends` across a region with no finishing leaf**, from `Ends` at its return. -/
theorem Ends.of_tree {c : Cert} {mask : List Bool} {nd : Frame.Run.Node} {f : SFunc}
    {e : Option Frame.Run.Node} (hent : entriesNoFinish true c.prog mask = true)
    (hs : SFunc.RunPrefix c nd f e) (hf : f.noFinish true mask = true)
    (hend : ∀ mid, e = some mid → Ends F Q mid none) : Ends F Q nd e := by
  intro loc fin
  have fa : FinishAhead (fun x => ∃ mid, e = some mid ∧ mid ∈ Frame.Run.spine nd.run ∧
      x ∈ Frame.Run.spine mid.run) (fun _ _ => True) nd e :=
    hs.finishAhead_of_tree hent (fun _ _ _ => trivial) hf fun mid h x hx => by
      subst h
      exact ⟨fun _ => ⟨mid, rfl, UniswapV4.PositionManager.Permit2.runSpine_end_mem hs.toSpine mid rfl,
        hx⟩, fun _ _ => trivial⟩
  obtain ⟨n, hn, hfin⟩ := finish_mem_of_suffix loc fin
  obtain ⟨mid, h, mem, -⟩ := (fa n hn).1 hfin
  exact hend mid h ((spine_suffix_of_mem mem).trans loc) fin

/-- **Cross an internal helper with no finishing leaf**, in `Ends`: the walk goes on at its return
node, in the caller's context, with the helper's results on the stack below its frame. -/
theorem Ends.call {c : Cert} {mask : List Bool} {nd : Frame.Run.Node} {f g : SFunc}
    {endN : Option Frame.Run.Node} {idx : Nat} {e : Entry} {d : U256} {rest : List U256}
    (hent : entriesNoFinish true c.prog mask = true) (hmk : mask.getD idx false = true)
    (found : c.prog[idx]? = some g) (entry : c.entries[idx]? = some e)
    (run : SFunc.RunPrefix c nd (.callNext idx f) endN) (hst : nd.start.state.stack = d :: rest)
    (k : ∀ mid, mid.start.context = nd.start.context →
      (∃ S1 : List U256, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      SFunc.RunPrefix c mid f endN → Ends F Q mid endN) :
    Ends F Q nd endN := by
  have hg := entry_noFinish hent hmk found
  cases run with
  | cut hop hpn => exact Ends.last hpn (not_finish_of_op hop (fun _ h => by cases h))
  | callHalt _ hg' hop next _ subrun =>
    cases Option.some.inj (hg'.symm.trans found)
    exact Ends.cons next (Ends.of_tree (e := none) hent subrun hg (fun _ h => by cases h))
  | @callRet _ nx mid _ e' _ _ _ _ he hg' hop next burn subrun hstack cont =>
    cases Option.some.inj (hg'.symm.trans found)
    cases Option.some.inj (he.symm.trans entry)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    have enterStack := (List.cons.inj st).2.symm
    have midCtx := subrun.end_context.1.trans (parentNext_context next).1
    obtain ⟨S1, len, stack⟩ := hstack
    rw [enterStack] at stack
    exact Ends.cons (e := some mid) next (Ends.of_tree hent subrun hg fun _ h => by
      cases Option.some.inj h
      exact Ends.irr (k mid midCtx ⟨S1, len, stack⟩ cont))

end

end Blanc.Lift
