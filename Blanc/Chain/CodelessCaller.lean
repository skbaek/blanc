import Blanc.Chain.CodelessRun
import Blanc.Chain.CodeHistoryRoute
import Blanc.Chain.CallEntryWarm
import Blanc.Chain.DelegateSpine

/-!
# A frame whose caller runs no code is its root's own frame, or delegated from it

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC admin facts). A child frame's caller is
the account its parent runs as, except under `DELEGATECALL`, where the child keeps its parent's
caller and account (`MessageOp.step_spawn_caller_kind`). So if every frame running as `a` runs
empty code (and so spawns nothing), a frame whose caller is `a` is its root's own frame, or the
root's own frame runs a `DELEGATECALL` on its spine, has caller `a`, and runs as the same account
(`root_codeless_caller`).
-/

namespace Blanc.Chain

open Jaune

/-- **A spawned child's caller is its parent's account**, unless the operation is a
`DELEGATECALL`, whose child keeps its parent's caller. -/
theorem MessageOp.step_spawn_caller_kind {ctx : CallContext} {s : Frame.State} {x : MessageOp}
    {child : Frame} {p : Pending} (h : MessageOp.step ctx s x = .spawn child p) :
    child.message.context.caller = ctx.recipient ∨
      (x = .delegatecall ∧ child.message.context.caller = ctx.caller) := by
  cases x <;> simp only [MessageOp.step, prepareCall.step, prepareCallAmsterdam.step, prepareCreate.step,
    prepareCreateAmsterdam.step, bind, Except.bind, pure, Except.pure, Except.assert,
    Frame.State.assertDynamic] at h
  all_goals repeat' split at h
  all_goals simp only [MessageOp.Outcome.ofExcept, MessageOp.Outcome.spawn.injEq, reduceCtorEq] at h
  all_goals (obtain ⟨rfl, rfl⟩ := h; first | exact .inl rfl | exact .inr ⟨rfl, rfl⟩)

/-- **A spawning step's child has the parent's account as caller**, or the step is a
`DELEGATECALL` and the child keeps the parent's caller and account. -/
theorem step_spawn_caller_kind {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hn : r.context.block.rules.stateGas = none) (hs : step r = .ok (.spawn child p pc)) :
    child.message.context.caller = r.context.recipient ∨
      (r.getOp = some (.next (.message .delegatecall)) ∧
        child.message.context.caller = r.context.caller ∧
        child.message.context.recipient = r.context.recipient) := by
  obtain ⟨op, hop, hm⟩ := spawn_opcode hs
  rcases MessageOp.step_spawn_caller_kind hm with h | ⟨rfl, h⟩
  · exact .inl h
  · exact .inr ⟨hop, h, delegatecall_spawn_recipient hn hm⟩

/-- The head visit of an event list. -/
def headVisit {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (path : List Nat) (kept fs : Bool) (enc : List CallContext) : Frame.Run.Visit :=
  ⟨⟨r, out, t⟩, path, kept, fs, enc⟩

/-- **The event-list form.** In the events of a run whose frames running as `a` all run empty
code, a frame start whose caller is `a` is the run's own head, or the run's own spine has a
`DELEGATECALL`, its caller is `a`, and it runs as the visited frame's account. -/
theorem eventsFrom_codeless_caller {a : Address} {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept fs : Bool) (enc : List CallContext)
    (counter : Nat) (hn : r.context.block.rules.stateGas = none)
    (hempty : ∀ v, Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept fs enc counter →
      v.node.start.context.recipient = a → v.node.start.context.code.size = 0)
    {v : Frame.Run.Visit} (hv : Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept fs enc counter)
    (hfs : v.frameStart = true) (hc : v.node.start.context.caller = a) :
    v = headVisit t path kept fs enc ∨
      ((∃ x ∈ Frame.Run.spine t, x.start.getOp = some (.next (.message .delegatecall))) ∧
        r.context.caller = a ∧ r.context.recipient = v.node.start.context.recipient) := by
  have hhead : Frame.Run.Event.visit (headVisit t path kept fs enc) ∈
      Frame.Run.eventsFrom t path kept fs enc counter := by
    unfold headVisit
    cases t <;> rw [Frame.Run.eventsFrom] <;> simp
  have own : r.context.recipient = a → r.context.code.size = 0 :=
    hempty _ hhead
  -- a child spawned at `r` whose caller is `a` is a delegated child
  have spawned : ∀ {child p pc}, step r = .ok (.spawn child p pc) →
      child.message.context.caller = a →
      r.getOp = some (.next (.message .delegatecall)) ∧ r.context.caller = a ∧
        child.message.context.recipient = r.context.recipient := by
    intro child p pc hs hca
    rcases step_spawn_caller_kind hn hs with h | ⟨hop, h1, h2⟩
    · have hcode := own (h.symm.trans hca)
      rw [step_emptyCode_any hcode] at hs
      cases hs
    · exact ⟨hop, h1.symm.trans hca, h2⟩
  -- a visit in a continuation that starts no frame
  have cont : ∀ {r' : Frame.Running} {out' : Except Fault Frame.Exit} (rest : Frame.Run r' (.exit out'))
      (path' : List Nat) (kept' : Bool), r'.context = r.context →
      (∀ x ∈ Frame.Run.spine rest, x ∈ Frame.Run.spine t) →
      (v = headVisit rest path' kept' false enc ∨
        ((∃ x ∈ Frame.Run.spine rest, x.start.getOp = some (.next (.message .delegatecall))) ∧
          r'.context.caller = a ∧ r'.context.recipient = v.node.start.context.recipient)) →
      ((∃ x ∈ Frame.Run.spine t, x.start.getOp = some (.next (.message .delegatecall))) ∧
        r.context.caller = a ∧ r.context.recipient = v.node.start.context.recipient) := by
    intro r' out' rest path' kept' hctx hsp h
    rcases h with h | ⟨⟨x, hx, hop⟩, h1, h2⟩
    · rw [h] at hfs
      cases hfs
    · exact ⟨⟨x, hsp x hx, hop⟩, hctx ▸ h1, hctx ▸ h2⟩
  cases t with
  | halt hs =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.mem_singleton, Frame.Run.Event.visit.injEq] at hv
    exact .inl hv
  | callDoneEnd hs he hres =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.mem_singleton, Frame.Run.Event.visit.injEq] at hv
    exact .inl hv
  | next hs rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact .inl rfl
    · refine .inr (cont rest _ _ rfl (fun x hx => ?_)
        (eventsFrom_codeless_caller rest _ _ false enc _ hn (fun w hw => hempty w ?_) hv hfs hc))
      · rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hx
      · rw [Frame.Run.eventsFrom]; exact List.mem_cons_of_mem _ hw
  | callDone hs he hres rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact .inl rfl
    · refine .inr (cont rest _ _ rfl (fun x hx => ?_)
        (eventsFrom_codeless_caller rest _ _ false enc _ hn (fun w hw => hempty w ?_) hv hfs hc))
      · rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hx
      · rw [Frame.Run.eventsFrom]; exact List.mem_cons_of_mem _ hw
  | @callRan _ child _ _ cr raw _ _ hs he run hres rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact .inl rfl
    · have hctx := step_spawn_enter_context hs he
      have hcrctx : cr.context = child.message.context := Frame.enter_run_context he
      have hhere : (⟨r, out, Frame.Run.callRan hs he run hres rest⟩ : Frame.Run.Node) ∈
          Frame.Run.spine (Frame.Run.callRan hs he run hres rest) := by
        rw [Frame.Run.spine]; exact List.mem_cons_self
      rcases List.mem_append.mp hv with hv | hv
      · rcases eventsFrom_codeless_caller run _ _ true _ 0 (hctx.1 ▸ hn)
            (fun w hw => hempty w (by
              rw [Frame.Run.eventsFrom]
              exact List.mem_cons_of_mem _ (List.mem_append_left _ hw))) hv hfs hc with
          h | ⟨-, h1, h2⟩
        · subst h
          obtain ⟨hop, hca, hrec⟩ := spawned hs (by rw [← hcrctx]; exact hc)
          exact .inr ⟨⟨_, hhere, hop⟩, hca, by
            show r.context.recipient = cr.context.recipient
            rw [hcrctx, hrec]⟩
        · obtain ⟨hop, hca, hrec⟩ := spawned hs (by rw [← hcrctx]; exact h1)
          exact .inr ⟨⟨_, hhere, hop⟩, hca, by rw [← h2, hcrctx, hrec]⟩
      · rcases List.mem_cons.mp hv with here | hv
        · cases here
        · refine .inr (cont rest _ _ rfl (fun x hx => ?_)
            (eventsFrom_codeless_caller rest _ _ false enc _ hn (fun w hw => hempty w ?_) hv hfs hc))
          · rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hx
          · rw [Frame.Run.eventsFrom]
            exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw))
  | @callRanEnd _ child _ _ cr raw _ hs he run hres =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact .inl rfl
    · have hctx := step_spawn_enter_context hs he
      have hcrctx : cr.context = child.message.context := Frame.enter_run_context he
      have hhere : (⟨r, out, Frame.Run.callRanEnd hs he run hres⟩ : Frame.Run.Node) ∈
          Frame.Run.spine (Frame.Run.callRanEnd hs he run hres) := by
        rw [Frame.Run.spine]; exact List.mem_singleton_self _
      rcases List.mem_append.mp hv with hv | hv
      · rcases eventsFrom_codeless_caller run _ _ true _ 0 (hctx.1 ▸ hn)
            (fun w hw => hempty w (by
              rw [Frame.Run.eventsFrom]
              exact List.mem_cons_of_mem _ (List.mem_append_left _ hw))) hv hfs hc with
          h | ⟨-, h1, h2⟩
        · subst h
          obtain ⟨hop, hca, hrec⟩ := spawned hs (by rw [← hcrctx]; exact hc)
          exact .inr ⟨⟨_, hhere, hop⟩, hca, by
            show r.context.recipient = cr.context.recipient
            rw [hcrctx, hrec]⟩
        · obtain ⟨hop, hca, hrec⟩ := spawned hs (by rw [← hcrctx]; exact h1)
          exact .inr ⟨⟨_, hhere, hop⟩, hca, by rw [← h2, hcrctx, hrec]⟩
      · cases List.mem_singleton.mp hv
termination_by sizeOf t

/-- **The root's own visit**: its frame's first node, at the empty path, kept, with no enclosing
frame. -/
def rootVisit (root : TopLevel.Execution) : Frame.Run.Visit :=
  headVisit root.run [] true true []

theorem rootVisit_mem (root : TopLevel.Execution) : rootVisit root ∈ root.run.visits := by
  refine List.mem_filterMap.mpr ⟨Frame.Run.Event.visit (rootVisit root), ?_, rfl⟩
  unfold rootVisit headVisit Frame.Run.events
  cases root.run <;> rw [Frame.Run.eventsFrom] <;> simp

/-- **A frame of a root whose caller is `a` is the root's own frame, or delegated from it**, if
every frame of the root running as `a` runs empty code: the root's own frame then has caller `a`,
runs a `DELEGATECALL` on its spine, and runs as the frame's account. -/
theorem root_codeless_caller {a : Address} {root : TopLevel.Execution}
    (hn : root.running.context.block.rules.stateGas = none)
    (hempty : ∀ v ∈ root.run.visits, v.node.start.context.recipient = a →
      v.node.start.context.code.size = 0)
    {u : Frame.Run.Visit} (hu : u ∈ root.run.visits) (hfs : u.frameStart = true)
    (hc : u.node.start.context.caller = a) :
    u = rootVisit root ∨
      ((∃ x ∈ Frame.Run.spine root.run, x.start.getOp = some (.next (.message .delegatecall))) ∧
        root.running.context.caller = a ∧ root.running.context.recipient = u.node.start.context.recipient) := by
  obtain ⟨ev, hev, hvisit⟩ := List.mem_filterMap.mp hu
  cases ev with
  | exit => cases hvisit
  | visit w =>
    simp only [Frame.Run.Event.visit?, Option.some.injEq] at hvisit
    subst w
    exact eventsFrom_codeless_caller root.run [] true true [] 0 hn
      (fun v hv => hempty v (List.mem_filterMap.mpr ⟨_, hv, rfl⟩)) hev hfs hc

end Blanc.Chain
