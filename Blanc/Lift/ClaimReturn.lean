import Blanc.Lift.DispatchEffects
import Blanc.Lift.LocatedFinish

/-! # A successful claim can depend on the caller's return data -/

namespace Blanc.Lift.BinaryDispatch.LocatedClaim

open Jaune Blanc.Chain

variable {F x : Frame.Run.Node} {c : Cert} {e : Option Frame.Run.Node} {Q : Prop}

/-- Follow a helper that may call out but cannot finish the frame.
The continuation sees both the helper's run and its caller's tail. -/
theorem resume {i : Nat} {mask : List Bool} {d : U256} {rest : List U256}
    {m : Memory} {f : SFunc}
    (checked : entriesNoFinish true c.prog mask = true) (marked : mask.getD i false = true)
    (hs : SFunc.RunPrefix c x (.callNext i f) e)
    (hc : x.start.context = F.start.context) (hst : x.start.state.stack = d :: rest)
    (hm : x.start.state.memory.ByteEq m)
    (k : ∀ g inner y, c.prog[i]? = some g → SFunc.RunSpine c inner g (some y) →
      inner.start.context = F.start.context → inner.start.state.stack = rest →
      inner.start.state.memory.ByteEq m → (⟨some F⟩ : SpineOrigin).At inner →
      SFunc.RunPrefix c y f e → LocatedClaim F Q y e) :
    LocatedClaim F Q x e := by
  intro loc
  cases hs with
  | cut hop last => exact SpineCut.cut hop rfl (by intro h; cases h) last
  | callHalt _ got hop next _ subrun =>
    exact SpineStep.step hop rfl (by intro h; cases h) next
      (subrun.finishAhead_of_tree checked (fun _ _ _ => trivial) (entry_noFinish checked marked got)
        (fun _ h => by cases h))
  | @callRet _ _ mid _ _ _ _ _ _ _ got hop next burn subrun _ cont =>
    have stack := burn.stack_eq
    rw [hst, List.singleton_append] at stack
    have after := k _ _ _ got subrun.toSpine ((parentNext_context next).1.trans hc)
      (List.cons.inj stack).2.symm (by rw [burn.memory_eq]; exact hm) (loc.next next)
      cont (subrun.toSpine.returnAt (loc.next next))
    refine SpineStep.step hop rfl (by intro h; cases h) next ?_
    exact subrun.finishAhead_of_tree (endN := some mid) checked (fun _ _ _ => trivial)
      (entry_noFinish checked marked got) (fun _ h => by cases Option.some.inj h; exact after)

/-- Tie a finishing RETURN to the root frame's exact exit. -/
theorem returned (hs : SFunc.RunPrefix c x (.last .return_) e)
    (k : ∀ data s, F.exit = .ok (.finished data s) →
      HaltOp.step x.start.context x.start.state .return_ = .ok (.finished data s) → Q) :
    LocatedClaim F Q x e := by
  intro loc
  apply FinishAhead.last hs
  intro fin
  have hop : x.start.getOp = some (.halt .return_) := hs.headOp_eq
  have eq := CallView.spine_exit_eq (F := F) ((loc F rfl).subset (spine_self_mem x))
  obtain ⟨bytes, st, finished⟩ := isFinishNode_exit fin
  refine k bytes st (eq.symm.trans finished) ?_
  rcases x with ⟨r, outcome, t⟩
  have stepEq : step r = (HaltOp.step r.context r.state .return_).map Step.exit := by
    unfold step
    rw [show r.getOp = some (.halt .return_) from hop]
  exact (prefix_of_halt t stepEq).2.symm.trans finished

end Blanc.Lift.BinaryDispatch.LocatedClaim
