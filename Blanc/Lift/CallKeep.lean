import Blanc.Lift.GasReach
import Blanc.Lift.CallViewTried
import Jaune.FrameRun.Adequacy

/-!
# The calls a walked frame makes (contract-neutral)

A run that passes only steps that go on in the frame (`CallFree`) makes no call. This module
turns that into statements about the calls a frame's run makes at its own level, as Chain's call-tracer view lists them (`CallView.tried`):

* `CallView.calls items`: the `.call` items of a list of items, in order, each with what its
  callee tried and the world after it; the instructions are dropped. It distributes over `++`
  (`CallView.calls_append`), and a run that makes no call tried no call (`CallView.calls_tried_callFree`).
* `RunKeeps r e Q`: some run of the frame from `r` ends in `e`, and the calls it made satisfy
  `Q`. Runs are unique, so this is a statement about *the* run: any run of the frame from `r`
  ends in `e` and made calls satisfying `Q` (`RunKeeps.calls`).
* Building it as a walk does, from the end back: a halting step made no call
  (`RunKeeps.halt`); a prefix that makes no call adds none (`RunKeeps.prefix`); a call whose
  callee's code ran, or completed at once (a precompile, an account with no code), adds itself in
  front, with its caller's context, message, start world, result, what the callee tried and the
  world the caller resumed in (`RunKeeps.ran`, `RunKeeps.done`).
-/

namespace Blanc.Lift

open Jaune

/-- **The run makes no call**: every transition it takes is a step the frame goes on with
(`.next`) or its last (`.stop`, `.halt`). -/
def CallFree {r : Frame.Running} {e : Frame.Run.End} : Frame.Run r e → Prop
  | .stop _ => True
  | .halt _ => True
  | .next _ rest => CallFree rest
  | .callDone .. | .callRan .. | .callDoneEnd .. | .callRanEnd .. => False

/-- Two runs that make no call make none joined. -/
theorem CallFree.append {r s : Frame.Running} {e : Frame.Run.End} (p : Frame.Run.Prefix r s)
    (t : Frame.Run s e) (hp : CallFree p) (ht : CallFree t) : CallFree (Frame.Run.append p t) := by
  cases p with
  | stop => rw [Frame.Run.stop_append]; exact ht
  | next h rest => rw [Frame.Run.append]; exact CallFree.append rest t hp ht
  | callDone => exact hp.elim
  | callRan => exact hp.elim
termination_by sizeOf p

/-- A prefix of the frame's run from `r` to `s` that makes no call. -/
abbrev CallFreePrefix (r s : Frame.Running) : Type := {p : Frame.Run.Prefix r s // CallFree p}

end Blanc.Lift

namespace Blanc.Chain

open Jaune Blanc.Lift

/-- **The calls a list of items made at its own level**, in order: the `.call` items, each with
what its callee tried and the world after it. -/
def CallView.calls : List CallView.Item → List CallView.Item
  | [] => []
  | .step _ :: rest => CallView.calls rest
  | .call made inside after :: rest => .call made inside after :: CallView.calls rest

theorem CallView.calls_append (a b : List CallView.Item) :
    CallView.calls (a ++ b) = CallView.calls a ++ CallView.calls b := by
  induction a with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | step => simp only [List.cons_append, CallView.calls, ih]
    | call => simp only [List.cons_append, CallView.calls, ih]

/-- A run that makes no call tried no call. -/
theorem CallView.calls_tried_callFree {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    (h : CallFree t) : CallView.calls (CallView.tried t) = [] := by
  cases t with
  | stop => simp only [CallView.tried, CallView.calls]
  | halt => simp only [CallView.tried, CallView.calls]
  | next hs rest =>
    simp only [CallView.tried, CallView.calls]
    exact CallView.calls_tried_callFree rest h
  | callDone => exact h.elim
  | callRan => exact h.elim
  | callDoneEnd => exact h.elim
  | callRanEnd => exact h.elim
termination_by sizeOf t

/-- **The calls are exactly these, in order**: `L` lists one call per predicate, and each call,
with what its callee tried, satisfies its predicate. -/
def CallView.CallsAre :
    List CallView.Item → List (CallView.Call → List CallView.Item → Prop) → Prop
  | [], [] => True
  | .call made inside _ :: L, P :: Ps => P made inside ∧ CallView.CallsAre L Ps
  | _, _ => False

theorem CallView.CallsAre.mono {L : List CallView.Item}
    {Ps Qs : List (CallView.Call → List CallView.Item → Prop)}
    (f : List.Forall₂ (fun P Q => ∀ made inside, P made inside → Q made inside) Ps Qs)
    (h : CallView.CallsAre L Ps) : CallView.CallsAre L Qs := by
  induction f generalizing L with
  | nil => cases L with
    | nil => trivial
    | cons i L => cases i <;> exact h.elim
  | cons hPQ _ ih => cases L with
    | nil => exact h.elim
    | cons i L => cases i with
      | step => exact h.elim
      | call made inside after => exact ⟨hPQ made inside h.1, ih h.2⟩

end Blanc.Chain

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- **Some run of the frame from `r` ends in `e`, and the calls it made at its own level satisfy
`Q`.** -/
def RunKeeps (r : Frame.Running) (e : Except Fault Frame.Exit)
    (Q : List CallView.Item → Prop) : Prop :=
  ∃ t : Frame.Run r (.exit e), Q (CallView.calls (CallView.tried t))

theorem RunKeeps.nonempty {r : Frame.Running} {e : Except Fault Frame.Exit}
    {Q : List CallView.Item → Prop} (h : RunKeeps r e Q) : Nonempty (Frame.Run r (.exit e)) :=
  let ⟨t, _⟩ := h
  ⟨t⟩

theorem RunKeeps.mono {r : Frame.Running} {e : Except Fault Frame.Exit}
    {Q Q' : List CallView.Item → Prop} (h : RunKeeps r e Q)
    (f : ∀ L, Q L → Q' L) : RunKeeps r e Q' :=
  let ⟨t, ht⟩ := h
  ⟨t, f _ ht⟩

/-- **It is a statement about any run of the frame**: any run from `r` ends in `e`, and the calls
it made satisfy `Q` (runs are unique). -/
theorem RunKeeps.calls {r : Frame.Running} {e : Except Fault Frame.Exit}
    {Q : List CallView.Item → Prop} (h : RunKeeps r e Q) {e' : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit e')) : e' = e ∧ Q (CallView.calls (CallView.tried t)) := by
  obtain ⟨u, hu⟩ := h
  have he : e' = e := Frame.Run.exit_unique t u
  subst he
  exact ⟨rfl, Subsingleton.elim u t ▸ hu⟩

/-- A step that halts makes no call. -/
theorem RunKeeps.halt {r : Frame.Running} {e : Except Fault Frame.Exit}
    (h : step r = e.map Step.exit) : RunKeeps r e (· = []) :=
  ⟨.halt h, by simp only [CallView.tried, CallView.calls]⟩

/-- A prefix that makes no call adds none. -/
theorem RunKeeps.prefix {r s : Frame.Running} {e : Except Fault Frame.Exit}
    {Q : List CallView.Item → Prop} (p : CallFreePrefix r s) (h : RunKeeps s e Q) :
    RunKeeps r e Q := by
  obtain ⟨t, ht⟩ := h
  refine ⟨Frame.Run.append p.1 t, ?_⟩
  rw [CallView.tried_append, CallView.calls_append, CallView.calls_tried_callFree p.1 p.2,
    List.nil_append]
  exact ht

/-- **A call whose callee's code ran**, followed by the caller's resumed run: the call comes
first, made in `r`'s context, with the child's message, the world its code started in, its
settled result, what its code tried, and the world the caller resumed in. -/
theorem RunKeeps.ran {r : Frame.Running} {child : Frame} {pending : Pending} {pc : Nat}
    {cr : Frame.Running} {raw : Except Fault Frame.Exit} {state : Frame.State}
    {e : Except Fault Frame.Exit} {Q : List CallView.Item → Prop}
    (spawn : step r = .ok (.spawn child pending pc)) (entered : enter child = .run cr)
    (c : Frame.Run cr (.exit raw))
    (restart : resumeCaller r.context.block.rules child pending (raw >>= settle child) = .ok state)
    (h : RunKeeps ⟨pc, r.context, state⟩ e Q) :
    RunKeeps r e fun L => ∃ L', L =
      .call ⟨some r.context, child.message, true, cr.state.world, raw >>= settle child⟩
        (CallView.tried c) state.world :: L' ∧ Q L' := by
  obtain ⟨t, ht⟩ := h
  exact ⟨.callRan spawn entered c restart t, _, by
    simp only [CallView.tried, CallView.calls], ht⟩

/-- **A call that completed at once** (a precompile, an account with no code, or a call refused
on entry), followed by the caller's resumed run. -/
theorem RunKeeps.done {r : Frame.Running} {child : Frame} {pending : Pending} {pc : Nat}
    {result : Except Fault Frame.Result} {state : Frame.State}
    {e : Except Fault Frame.Exit} {Q : List CallView.Item → Prop}
    (spawn : step r = .ok (.spawn child pending pc)) (entered : enter child = .done result)
    (restart : resumeCaller r.context.block.rules child pending result = .ok state)
    (h : RunKeeps ⟨pc, r.context, state⟩ e Q) :
    RunKeeps r e fun L => ∃ L', L =
      .call ⟨some r.context, child.message, false, child.enteredWorld, result⟩ []
        state.world :: L' ∧ Q L' := by
  obtain ⟨t, ht⟩ := h
  exact ⟨.callDone spawn entered restart t, _, by
    simp only [CallView.tried, CallView.calls], ht⟩

/-- A halting step: the calls are exactly none. -/
theorem RunKeeps.haltAre {r : Frame.Running} {e : Except Fault Frame.Exit}
    (h : step r = e.map Step.exit) : RunKeeps r e (CallView.CallsAre · []) :=
  (RunKeeps.halt h).mono fun L hL => by subst hL; trivial

/-- **A call whose callee's code ran comes first**, and satisfies `P` given what the callee's
run keeps (`Qc`); the caller's resumed run keeps the rest. -/
theorem RunKeeps.ranAre {r : Frame.Running} {child : Frame} {pending : Pending} {pc : Nat}
    {cr : Frame.Running} {raw : Except Fault Frame.Exit} {state : Frame.State}
    {e : Except Fault Frame.Exit} {Qc : List CallView.Item → Prop}
    {P : CallView.Call → List CallView.Item → Prop}
    {Ps : List (CallView.Call → List CallView.Item → Prop)}
    (spawn : step r = .ok (.spawn child pending pc)) (entered : enter child = .run cr)
    (callee : RunKeeps cr raw Qc)
    (restart : resumeCaller r.context.block.rules child pending (raw >>= settle child) = .ok state)
    (hP : ∀ c : Frame.Run cr (.exit raw), Qc (CallView.calls (CallView.tried c)) →
      P ⟨some r.context, child.message, true, cr.state.world, raw >>= settle child⟩
        (CallView.tried c))
    (h : RunKeeps ⟨pc, r.context, state⟩ e (CallView.CallsAre · Ps)) :
    RunKeeps r e (CallView.CallsAre · (P :: Ps)) := by
  obtain ⟨c, hc⟩ := callee
  exact (RunKeeps.ran spawn entered c restart h).mono fun L ⟨L', hL, hL'⟩ => by
    subst hL
    exact ⟨hP c hc, hL'⟩

/-- **A call that completed at once comes first**, and satisfies `P`; the caller's resumed run
keeps the rest. -/
theorem RunKeeps.doneAre {r : Frame.Running} {child : Frame} {pending : Pending} {pc : Nat}
    {result : Except Fault Frame.Result} {state : Frame.State}
    {e : Except Fault Frame.Exit} {P : CallView.Call → List CallView.Item → Prop}
    {Ps : List (CallView.Call → List CallView.Item → Prop)}
    (spawn : step r = .ok (.spawn child pending pc)) (entered : enter child = .done result)
    (restart : resumeCaller r.context.block.rules child pending result = .ok state)
    (hP : P ⟨some r.context, child.message, false, child.enteredWorld, result⟩ [])
    (h : RunKeeps ⟨pc, r.context, state⟩ e (CallView.CallsAre · Ps)) :
    RunKeeps r e (CallView.CallsAre · (P :: Ps)) :=
  (RunKeeps.done spawn entered restart h).mono fun L ⟨L', hL, hL'⟩ => by
    subst hL
    exact ⟨hP, hL'⟩

private theorem step_exit_of_map {o : Except Fault Frame.Exit} {st : Step}
    (h : o.map Step.exit = .ok st) : ∃ x, st = .exit x := by
  cases o with
  | error => cases h
  | ok x => exact ⟨x, (Except.ok.inj h).symm⟩

/-- **A run from a halting instruction makes no call**: any run of the frame from an instruction
that decodes as a halting one (`STOP`, `RETURN`, `REVERT`, …) is that instruction's halt. So a
finishing theorem that gives `Nonempty` a run from such an instruction gives that the calls are
exactly none. -/
theorem RunKeeps.ofHaltOp {r : Frame.Running} {e : Except Fault Frame.Exit} {l : HaltOp}
    (decode : HaltOp.At r.context.code r.pc l) (run : Nonempty (Frame.Run r (.exit e))) :
    RunKeeps r e (CallView.CallsAre · []) := by
  obtain ⟨t⟩ := run
  have hs := step_of_halt decode
  refine ⟨t, ?_⟩
  cases t with
  | halt h => simp only [CallView.tried, CallView.calls]; trivial
  | next h rest =>
    obtain ⟨x, hx⟩ := step_exit_of_map (hs.symm.trans h)
    cases hx
  | callDone h =>
    obtain ⟨x, hx⟩ := step_exit_of_map (hs.symm.trans h)
    cases hx
  | callRan h =>
    obtain ⟨x, hx⟩ := step_exit_of_map (hs.symm.trans h)
    cases hx
  | callDoneEnd h =>
    obtain ⟨x, hx⟩ := step_exit_of_map (hs.symm.trans h)
    cases hx
  | callRanEnd h =>
    obtain ⟨x, hx⟩ := step_exit_of_map (hs.symm.trans h)
    cases hx

end Blanc.Lift
