import Blanc.Chain.HistoryFrames
import Jaune.FrameRun.Unique

/-!
# What a run tried, read at a call it reached

Contract-neutral facts about Chain's call-tracer view `CallView.tried` over Jaune's frame runs:
what a prefix followed by a run tried is what each tried (`CallView.tried_append`), and a call
that some prefix of the frame reaches is in what *any* whole run of the frame tried, with its
caller, message, start world and result (`CallView.tried_call_at`; Jaune's runs to an exit are a
`Subsingleton`). A statement about a call a walk reaches through a `Frame.Run.Prefix` is thereby a
statement about the frame's run.
-/

namespace Blanc.Chain

open Jaune

/-- What a prefix followed by a run tried is what each tried, in order. -/
theorem CallView.tried_append {r s e} (p : Frame.Run r (.at s)) (t : Frame.Run s e) :
    CallView.tried (Frame.Run.append p t) = CallView.tried p ++ CallView.tried t := by
  cases p with
  | stop => simp only [Frame.Run.stop_append, CallView.tried, List.nil_append]
  | next hs rest =>
    simp only [Frame.Run.append, CallView.tried, CallView.tried_append rest t, List.cons_append]
  | callDone hs he hr rest =>
    simp only [Frame.Run.append, CallView.tried, CallView.tried_append rest t, List.cons_append]
  | callRan hs he child hr rest =>
    simp only [Frame.Run.append, CallView.tried, CallView.tried_append rest t, List.cons_append]
termination_by sizeOf p

/-- **A call the frame reaches is in what any run of the frame tried.** If some prefix of the
frame's run from `r` reaches `q`, whose step opens `child`, which enters its code as `cr`, then
what any whole run of the frame from `r` tried has, at the instruction `q`, the call of `child`,
made in `q`'s context, starting in `cr`'s world, with what the callee's run tried inside it. -/
theorem CallView.tried_call_at {r q : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (p : Frame.Run.Prefix r q)
    {child : Frame} {pending : Pending} {pc' : Nat} {cr : Frame.Running}
    (hs : step q = .ok (.spawn child pending pc')) (he : enter child = .run cr) :
    ∃ pre raw, ∃ c : Frame.Run cr (.exit raw), ∃ after post,
      CallView.tried t = pre ++ .step q ::
        .call ⟨some q.context, child.message, true, cr.state.world, raw >>= settle child⟩
          (CallView.tried c) after :: post := by
  have hq : Frame.run q = out :=
    (Frame.Run.run_eq_of_prefix p).symm.trans ((Frame.run_iff r out).mp ⟨t⟩)
  obtain ⟨u⟩ : Nonempty (Frame.Run q (.exit out)) := (Frame.run_iff q out).mpr hq
  rw [Subsingleton.elim t (Frame.Run.append p u), CallView.tried_append]
  refine ⟨CallView.tried p, ?_⟩
  cases u with
  | halt h =>
    rw [hs] at h
    cases out <;> cases h
  | next h rest => cases hs.symm.trans h
  | callDone h he' hr rest =>
    cases hs.symm.trans h
    cases he.symm.trans he'
  | callDoneEnd h he' hr =>
    cases hs.symm.trans h
    cases he.symm.trans he'
  | @callRan _ child' pending' pc'' cr' raw state _ h he' c hr rest =>
    cases hs.symm.trans h
    cases he.symm.trans he'
    exact ⟨raw, c, state.world, CallView.tried rest, by rw [CallView.tried]⟩
  | @callRanEnd _ child' pending' pc'' cr' raw _ h he' c hr =>
    cases hs.symm.trans h
    cases he.symm.trans he'
    exact ⟨raw, c, cr.state.world, [], by rw [CallView.tried]⟩

end Blanc.Chain
