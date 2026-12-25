import Blanc.Chain.CodeHistoryNoDeletion
import Blanc.Chain.StaticCallFacts

/-!
# A static call emits no log

Contract-neutral, on forks without state gas. A static frame cannot run `LOG`, `SELFDESTRUCT` or a
creation, and every call it makes is static too, so it ends with the logs it was entered with
(`static_run_logs`). A child is entered with no logs, and its caller appends the logs of a child
that succeeds. So a caller resumes from a static call with exactly the logs it had
(`static_call_logs`), whatever code the callee runs and however the call ends.
-/

namespace Blanc.Chain

open Jaune

private theorem startState_logs {f : Frame}
    (hn : f.message.context.block.rules.stateGas = none) : f.startState.substate.logs = [] := by
  simp only [Frame.startState, Message.transferLogs, hn]

/-- The logs of a child that succeeds, when the child is static and emits none itself. -/
private theorem settled_logs {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (hn : r.context.block.rules.stateGas = none)
    {cr : Frame.Running} {raw : Except Fault Frame.Exit} (he : enter child = .run cr)
    (kept : cr.context.block.rules.stateGas = none →
      ∀ e, raw = .ok e → e.state.substate.logs = cr.state.substate.logs)
    {o g m w sub tr} (hr : (raw >>= settle child) = .ok (.success o g m w sub tr)) :
    sub.logs = [] := by
  have hcn : child.message.context.block.rules.stateGas = none := by rw [step_spawn_block hs]; exact hn
  obtain ⟨e, hraw, hsettle⟩ := Except.bind_eq_ok hr
  rw [settle_success_logs hcn hsettle, kept (by rw [Frame.enter_run_context he]; exact hcn) e hraw,
    enterWith_substate he, startState_logs hcn]

private theorem done_logs {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (hn : r.context.block.rules.stateGas = none)
    {res : Except Fault Frame.Result} (he : enter child = .done res)
    {o g m w sub tr} (hr : res = .ok (.success o g m w sub tr)) : sub.logs = [] := by
  have hcn : child.message.context.block.rules.stateGas = none := by rw [step_spawn_block hs]; exact hn
  subst hr
  obtain ⟨e, hsettle, same⟩ := enterWith_done_success he
  rw [settle_success_logs hcn hsettle, same, startState_logs hcn]

/-- A caller whose child, if it succeeds, has no logs resumes with the logs of the spawning step. -/
private theorem resumeCaller_logs {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (hn : r.context.block.rules.stateGas = none)
    {rules : ForkRules} {res : Except Fault Frame.Result}
    (silent : ∀ {o g m w sub tr}, res = .ok (.success o g m w sub tr) → sub.logs = []) :
    (∀ s, resumeCaller rules child p res = .ok s → s.substate.logs = r.state.substate.logs) ∧
      ∀ e, resumeCaller rules child p res = .error (.ok e) →
        e.state.substate.logs = r.state.substate.logs := by
  unfold resumeCaller
  constructor
  all_goals
    intro s h
    split at h
    · cases h
    · rename_i result
      have same : resumedLogs child.checkpoint result = r.state.substate.logs := by
        rw [← (step_spawn_records hn hs).logs]
        cases result with
        | success => simp only [resumedLogs, silent rfl, List.append_nil]
        | revert | halt => rfl
      split at h
      all_goals first
        | cases h; done
        | (rename_i hr; cases h; exact (resume_records hr).2.trans same)

/-- A step of a static frame keeps the logs. -/
private theorem static_step_logs {r : Frame.Running} {out : Step}
    (hst : r.context.isStatic = true) (hn : r.context.block.rules.stateGas = none)
    (h : step r = .ok out) : StepSameRecords r.state out := by
  rcases step_records hn h with same | ⟨dynamic, -⟩
  · exact same
  · rw [hst] at dynamic; cases dynamic

/-- **A static frame emits no log**: at any exit its logs are the ones it was entered with. -/
theorem static_run_logs {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (hst : r.context.isStatic = true)
    (hn : r.context.block.rules.stateGas = none) {e : Frame.Exit} (hx : out = .ok e) :
    e.state.substate.logs = r.state.substate.logs := by
  have inner {child : Frame} {p pc} {cr : Frame.Running} (hs : step r = .ok (.spawn child p pc))
      (he : enter child = .run cr) : cr.context.isStatic = true := by
    rw [Frame.enter_run_context he]
    exact (step_spawn_static hs hst).2
  cases t with
  | halt hs => subst hx; exact (static_step_logs hst hn hs).logs
  | next hs rest =>
    exact (static_run_logs rest hst hn hx).trans (static_step_logs hst hn hs).logs
  | callDone hs he hres rest =>
    exact (static_run_logs rest hst hn hx).trans
      ((resumeCaller_logs hs hn (done_logs hs hn he)).1 _ hres)
  | callRan hs he run hres rest =>
    exact (static_run_logs rest hst hn hx).trans ((resumeCaller_logs hs hn
      (settled_logs hs hn he fun hcn _ => static_run_logs run (inner hs he) hcn)).1 _ hres)
  | callDoneEnd hs he hres =>
    subst hx; exact (resumeCaller_logs hs hn (done_logs hs hn he)).2 _ hres
  | callRanEnd hs he run hres =>
    subst hx; exact (resumeCaller_logs hs hn
      (settled_logs hs hn he fun hcn _ => static_run_logs run (inner hs he) hcn)).2 _ hres
termination_by sizeOf t

/-- **A caller resumes from a static call with the logs it had**, whatever the call did. -/
theorem static_call_logs {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (hst : child.message.context.isStatic = true)
    (hn : r.context.block.rules.stateGas = none) {rules : ForkRules}
    {res : Except Fault Frame.Result} {s : Frame.State}
    (ran : enter child = .done res ∨ ∃ (cr : Frame.Running) (raw : Except Fault Frame.Exit),
      Nonempty (Frame.Run cr (.exit raw)) ∧ enter child = .run cr ∧ res = raw >>= settle child)
    (hres : resumeCaller rules child p res = .ok s) :
    s.substate.logs = r.state.substate.logs := by
  refine (resumeCaller_logs hs hn ?_).1 _ hres
  intro o g m w sub tr hr
  rcases ran with he | ⟨cr, raw, ⟨run⟩, he, rfl⟩
  · exact done_logs hs hn he hr
  · exact settled_logs hs hn he (fun hcn _ => static_run_logs run
      (by rw [Frame.enter_run_context he]; exact hst) hcn) hr

end Blanc.Chain
