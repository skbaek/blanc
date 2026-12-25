import Blanc.Lift.SpineFinish
import Blanc.Lift.SpineAll
import Blanc.Chain.SegmentBridgeEnd
import Blanc.Chain.SpawnFinished

/-! # Exit-world effects from located calls to internal helpers

Keep the root spine available at the call site. A successful return lets
the caller use the helper's actual execution and continue at its exit.
A helper that stops before returning cannot finish the frame when its
entry and callees are covered by the no-finish check. -/

namespace Blanc.Lift

open Jaune Blanc.Chain

def ExitEffect (Q : World → Prop) (fin : Frame.Run.Node) : Prop :=
  ∀ w, exitWorld? fin.exit = some w → Q w

def LocatedFinish (F : Frame.Run.Node) (Q : World → Prop)
    (x : Frame.Run.Node) (e : Option Frame.Run.Node) : Prop :=
  (⟨some F⟩ : SpineOrigin).At x → FinishAhead (ExitEffect Q) (fun _ _ => False) x e

variable {F x : Frame.Run.Node} {Q : World → Prop} {c : Cert} {w : World}
  {e : Option Frame.Run.Node} {f g : SFunc} {C : Frame.Run.Node → Spawn → Prop}

/-- **A run at a halt** exits with what the halt instruction gives there. -/
theorem exit_of_halt {l : HaltOp} (hs : SFunc.RunPrefix c x (.last l) e) :
    x.exit = HaltOp.step x.start.context x.start.state l := by
  have hop : x.start.getOp = some (.halt l) := hs.headOp_eq
  rcases x with ⟨r, outcome, t⟩
  refine (prefix_of_halt t ?_).2
  unfold step
  rw [show r.getOp = some (.halt l) from hop]

theorem FinishAhead.returnWorld (hs : SFunc.RunPrefix c x (.last .return_) e)
    (keeps : ∀ data s, HaltOp.step x.start.context x.start.state .return_ = .ok (.finished data s) →
      s.world = x.start.state.world) (effect : Q x.start.state.world) :
    FinishAhead (ExitEffect Q) C x e := by
  apply FinishAhead.last hs
  intro fin post out
  obtain ⟨bytes, st, finished⟩ := isFinishNode_exit fin
  rw [finished] at out
  change some st.world = some post at out
  exact (Option.some.inj out) ▸ ((keeps bytes st ((exit_of_halt hs).symm.trans finished)).symm ▸ effect)

theorem FinishAhead.committed (route : FinishAhead (ExitEffect Q) C F none)
    (finished : Frame.rawFinished F.exit = true) (exit : exitWorld? F.exit = some w) : Q w := by
  obtain ⟨last, listed, done⟩ := spine_last_finish F.run finished
  have member := List.mem_of_getLast? listed
  have lastExit := CallView.spine_exit_eq (F := F) member
  exact (route last member).1 done w (lastExit ▸ exit)

namespace LocatedFinish

instance : SpineStep (LocatedFinish F Q) where
  step hop quiet free next k loc := SpineStep.step hop quiet free next (k (loc.next next))

instance : SpineCut (LocatedFinish F Q) where
  cut hop quiet free last _ := SpineCut.cut hop quiet free last

theorem revert (hs : SFunc.RunPrefix c x (.last .revert) e) : LocatedFinish F Q x e :=
  fun _ => FinishAhead.revert hs

theorem call {i : Nat} {mask : List Bool} {d : U256} {rest : List U256}
    (checked : entriesNoFinish false c.prog mask = true) (marked : mask.getD i false = true)
    (hs : SFunc.RunPrefix c x (.callNext i f) e)
    (hc : x.start.context = F.start.context) (hst : x.start.state.stack = d :: rest)
    (hw : x.start.state.world = w)
    (k : ∀ g inner y, c.prog[i]? = some g → SFunc.RunSpine c inner g (some y) →
      inner.start.context = F.start.context → inner.start.state.stack = rest →
      inner.start.state.world = w → (⟨some F⟩ : SpineOrigin).At inner →
      SFunc.RunPrefix c y f e → y.start.context = F.start.context → LocatedFinish F Q y e) :
    LocatedFinish F Q x e := by
  intro loc
  cases hs with
  | cut hop last => exact SpineCut.cut hop rfl (by intro h; cases h) last
  | callHalt _ got hop next _ subrun =>
    exact SpineStep.step hop rfl (by intro h; cases h) next
      (subrun.finishAhead_of_tree checked (fun h => by cases h) (entry_noFinish checked marked got)
        (fun _ h => by cases h))
  | @callRet _ _ mid _ _ _ _ _ _ _ got hop next burn subrun _ cont =>
    have stack := burn.stack_eq
    rw [hst, List.singleton_append] at stack
    have ctx := (parentNext_context next).1.trans hc
    have after := k _ _ _ got subrun.toSpine ctx (List.cons.inj stack).2.symm (burn.world_eq.trans hw)
      (loc.next next) cont (subrun.end_context.1.trans ctx) (subrun.toSpine.returnAt (loc.next next))
    refine SpineStep.step hop rfl (by intro h; cases h) next ?_
    exact subrun.finishAhead_of_tree (endN := some mid) checked (fun h => by cases h) (entry_noFinish checked marked got)
      (fun _ h => by cases Option.some.inj h; exact after)

end LocatedFinish
end Blanc.Lift
