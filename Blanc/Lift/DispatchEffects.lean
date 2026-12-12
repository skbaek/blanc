import Blanc.Lift.BinaryDispatch
import Blanc.Lift.SpineStoreEffects
import Blanc.Chain.SegmentBridgeEnd
import Blanc.Chain.SpawnFinished

/-! # Storage effects beneath a binary selector dispatch

The caller supplies effects for the returning helper entries. For a
committed frame the no-finish check rules out all other exits from those
helpers, including a stopped call with no resumed caller. -/

namespace Blanc.Lift.BinaryDispatch

open Jaune Blanc.Chain

variable {F : Frame.Run.Node} {code : ByteArray} {c : Cert}

/-- An invocation which cannot finish this frame must return if the frame
commits. The prefix run records the node where the caller resumes. -/
theorem return_of_noFinish {mask : List Bool} {x : Frame.Run.Node} {i : Nat}
    {f : SFunc} {e : Option Frame.Run.Node}
    (quiet : entriesNoFinish false c.prog mask = true) (marked : mask.getD i false = true)
    (got : c.prog[i]? = some f) (hs : SFunc.RunPrefix c x f e)
    (committed : Frame.rawFinished x.exit = true) :
    ∃ y, e = some y ∧ SFunc.RunSpine c x f (some y) := by
  cases e with
  | some y => exact ⟨y, rfl, hs.toSpine⟩
  | none =>
    have no : FinishAhead (fun _ => False) (fun _ _ => False) x none :=
      hs.finishAhead_of_tree quiet (fun h => by cases h) (entry_noFinish quiet marked got)
        (fun _ h => by cases h)
    obtain ⟨last, atEnd, done⟩ := spine_last_finish x.run committed
    exact ((no last (List.mem_of_getLast? atEnd)).1 done).elim

/-- A claim about the root frame, required at every successful exit.
Internal helpers may make message calls. -/
def LocatedClaim (F : Frame.Run.Node) (Q : Prop) (x : Frame.Run.Node)
    (e : Option Frame.Run.Node) : Prop :=
  (⟨some F⟩ : SpineOrigin).At x → FinishAhead (fun _ => Q) (fun _ _ => True) x e

namespace LocatedClaim

variable {x : Frame.Run.Node} {Q : Prop}

instance : SpineStep (LocatedClaim F Q) where
  step hop localOp free next k loc := SpineStep.step hop localOp free next (k (loc.next next))

instance : SpineCut (LocatedClaim F Q) where
  cut hop localOp free last _ := SpineCut.cut hop localOp free last

theorem committed (done : Frame.rawFinished F.exit = true) (route : LocatedClaim F Q F none) :
    Q := by
  obtain ⟨fin, atEnd, ok⟩ := spine_last_finish F.run done
  have here : (⟨some F⟩ : SpineOrigin).At F := fun _ h => by cases Option.some.inj h; exact List.suffix_rfl
  exact (route here fin (List.mem_of_getLast? atEnd)).1 ok

/-- A checked callee can only contribute a successful exit by returning.
Its run suffices when the conclusion is independent of the caller's tail. -/
theorem call {i : Nat} {mask : List Bool} {d : U256} {rest : List U256}
    {m : Memory} {f : SFunc} {e : Option Frame.Run.Node}
    (checked : entriesNoFinish true c.prog mask = true) (marked : mask.getD i false = true)
    (hs : SFunc.RunPrefix c x (.callNext i f) e)
    (hc : x.start.context = F.start.context) (hst : x.start.state.stack = d :: rest)
    (hm : x.start.state.memory.ByteEq m)
    (k : ∀ g inner y, c.prog[i]? = some g → SFunc.RunSpine c inner g (some y) →
      inner.start.context = F.start.context → inner.start.state.stack = rest →
      inner.start.state.memory.ByteEq m → (⟨some F⟩ : SpineOrigin).At inner → Q) :
    LocatedClaim F Q x e := by
  intro loc
  cases hs with
  | cut hop last => exact SpineCut.cut hop rfl (by intro h; cases h) last
  | callHalt _ got hop next _ subrun =>
    exact SpineStep.step hop rfl (by intro h; cases h) next
      (subrun.finishAhead_of_tree checked (fun _ _ _ => trivial) (entry_noFinish checked marked got)
        (fun _ h => by cases h))
  | callRet _ _ got _ next burn subrun _ _ =>
    have stack := burn.stack_eq
    rw [hst, List.singleton_append] at stack
    have result := k _ _ _ got subrun.toSpine ((parentNext_context next).1.trans hc)
      (List.cons.inj stack).2.symm (by rw [burn.memory_eq]; exact hm) (loc.next next)
    exact FinishAhead.of_all (fun _ => result) (fun _ _ => trivial)

end LocatedClaim

theorem Search.effects (d : Search c) {mask quiet : List Bool} {sels : List U256}
    {effects : List Nat} {P : Frame.Run.Node → Prop} {Q : Prop}
    (certified : Cert.check code c = true) (bytes : F.start.context.code = code)
    (entered : F.start.Entered) (committed : Frame.rawFinished F.exit = true)
    (checked : entriesWithEffects c.prog mask effects = true)
    (targets : sels.all (fun s => mask.getD (d.index s) false) = true)
    (noFinish : entriesNoFinish false c.prog quiet = true)
    (helpers : effects.all (fun i => quiet.getD i false) = true)
    (which : word F.start.context.calldata ∈ sels)
    (start : ∀ x : Frame.Run.Node, x.start.state.world = F.start.state.world → P x)
    (step : ∀ a b : Frame.Run.Node, (⟨some F⟩ : SpineOrigin).At a →
      a.parentNext = some b → ¬IsSStoreNode a → P a → P b)
    (last : ∀ a : Frame.Run.Node, (⟨some F⟩ : SpineOrigin).At a → a.parentNext = none → P a → Q)
    (special : ∀ i ∈ effects, ∀ g a b, c.prog[i]? = some g →
      SFunc.RunSpine c a g (some b) → (⟨some F⟩ : SpineOrigin).At a → P a → P b) : Q := by
  apply LocatedClaim.committed committed
  refine d.run (R := LocatedClaim F Q) certified bytes entered rfl (fun _ run _ => FinishAhead.revert run) ?_
  intro f x got run _ _ _ world loc
  suffices result : Q from FinishAhead.of_all (fun _ => result) (fun _ _ => trivial)
  let I := fun a => (⟨some F⟩ : SpineOrigin).At a ∧ P a
  refine Through.of_entry (P := I) (Q := Q) checked ?_ ?_ ?_
    (List.all_eq_true.mp targets _ which) got run ⟨loc, start _ world⟩
  · intro a b next free prior
    exact ⟨prior.1.next next, step _ _ prior.1 next free prior.2⟩
  · intro a endNode prior
    exact last _ prior.1 endNode prior.2
  · intro i hi g a e found sub prior
    have atNode := (prior.1 F rfl).subset (spine_self_mem a)
    have ok : Frame.rawFinished a.exit = true := by
      rw [CallView.spine_exit_eq (F := F) atNode]
      exact committed
    obtain ⟨b, rfl, ran⟩ := return_of_noFinish noFinish (List.all_eq_true.mp helpers _ hi) found sub ok
    exact ⟨ran.returnAt prior.1, special i hi g a b found ran prior.1 prior.2⟩

end Blanc.Lift.BinaryDispatch
