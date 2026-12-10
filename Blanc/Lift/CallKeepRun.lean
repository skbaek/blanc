import Blanc.Lift.CallKeepReach

/-!
# Whole runs that keep their calls, and the calls a child's code makes (contract-neutral)

Three small facts the call-keeping walks of `CallKeep` and `CallKeepReach` lack:

* a whole run that makes no call keeps exactly none (`RunKeeps.callFree`), and a prefix that makes
  no call adds none to a stretch (`ReachKeeps.prefix`); a run that keeps one call names its item
  (`RunKeeps.single`);
* `ChildKeeps child Q`: whatever any run of the code `child` enters ends in, the calls it made at
  its own level satisfy `Q`. Runs are unique, so one run that keeps `Q` gives it
  (`RunKeeps.childKeeps`);
* a call that settles either at entry or after its callee's code ran (a `TakeTransferSettles`-like
  disjunction) comes first with its caller and message, whichever way it settled, and its item is
  the child's (`CallItemOf`: nothing inside when the code did not run, else exactly what the
  child's run tried) (`RunKeeps.settledAre`).
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- **A run that makes no call keeps exactly none.** -/
theorem RunKeeps.callFree {r : Frame.Running} {e : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit e)) (h : CallFree t) : RunKeeps r e (CallView.CallsAre · []) :=
  ⟨t, by rw [CallView.calls_tried_callFree t h]; trivial⟩

/-- A prefix that makes no call, then a stretch: the stretch's calls. -/
theorem ReachKeeps.prefix {r s : Frame.Running} {Q : List CallView.Item → Prop}
    {P : Frame.Running → Prop} (p : CallFreePrefix r s) (h : ReachKeeps s Q P) :
    ReachKeeps r Q P := by
  obtain ⟨e, q, hq, he⟩ := h
  refine ⟨e, Frame.Run.append p.1 q, ?_, he⟩
  rw [CallView.tried_append, CallView.calls_append, CallView.calls_tried_callFree p.1 p.2,
    List.nil_append]
  exact hq

/-- **What a child's code does keeps `Q`**: every run of the code `child` enters, whatever it ends
in, made calls at its own level satisfying `Q`. -/
def ChildKeeps (child : Frame) (Q : List CallView.Item → Prop) : Prop :=
  ∀ cr, enter child = .run cr → ∀ e (t : Frame.Run cr (.exit e)),
    Q (CallView.calls (CallView.tried t))

/-- One run of the entered code that keeps `Q` gives that every run does (runs are unique). -/
theorem RunKeeps.childKeeps {child : Frame} {cr : Frame.Running} {e : Except Fault Frame.Exit}
    {Q : List CallView.Item → Prop} (entered : enter child = .run cr) (h : RunKeeps cr e Q) :
    ChildKeeps child Q := by
  intro cr' entered' e' t
  cases entered.symm.trans entered'
  exact (h.calls t).2

theorem ChildKeeps.mono {child : Frame} {Q Q' : List CallView.Item → Prop}
    (h : ChildKeeps child Q) (f : ∀ L, Q L → Q' L) : ChildKeeps child Q' :=
  fun cr entered e t => f _ (h cr entered e t)

/-- **The call item of `child`**: either the child completed at entry (its code did not run), the
item starting in the world the child entered on, with what entry returned and nothing inside; or
the child's code ran from `cr` to `raw`, the item starting in `cr`'s world, its result `raw`
settled, and inside it exactly what that run of the child's code tried. -/
def CallItemOf (child : Frame) (made : CallView.Call) (inside : List CallView.Item) : Prop :=
  (made.ranCode = false ∧ enter child = .done made.result ∧ made.start = child.enteredWorld ∧
    inside = []) ∨
  (made.ranCode = true ∧ ∃ cr raw, ∃ c : Frame.Run cr (.exit raw), enter child = .run cr ∧
    made.start = cr.state.world ∧ made.result = raw >>= settle child ∧ inside = CallView.tried c)

/-- **A call that settled, whichever way, comes first**: a child that completed at entry with
`result`, or whose code ran to `raw` settling to `result`, is a call made in `r`'s context with
the child's message, and is the child's call item (`CallItemOf`); the caller's resumed run keeps
the rest. -/
theorem RunKeeps.settledAre {r : Frame.Running} {child : Frame} {pending : Pending} {pc : Nat}
    {resumed : Frame.State} {result : Frame.Result} {e : Except Fault Frame.Exit}
    {Ps : List (CallView.Call → List CallView.Item → Prop)}
    (spawn : step r = .ok (.spawn child pending pc))
    (settled : enter child = .done (.ok result) ∨
      ∃ running raw, enter child = .run running ∧
        Nonempty (Frame.Run running (.exit (.ok raw))) ∧ settle child raw = .ok result)
    (restart : resumeCaller r.context.block.rules child pending (.ok result) = .ok resumed)
    (tail : RunKeeps ⟨pc, r.context, resumed⟩ e (CallView.CallsAre · Ps)) :
    RunKeeps r e (CallView.CallsAre · ((fun made inside =>
      made.caller = some r.context ∧ made.message = child.message ∧
        CallItemOf child made inside) :: Ps)) := by
  rcases settled with finished | ⟨running, raw, entered, ⟨run⟩, resultEq⟩
  · exact RunKeeps.doneAre spawn finished restart ⟨rfl, rfl, .inl ⟨rfl, finished, rfl, rfl⟩⟩ tail
  · have resumeRaw : resumeCaller r.context.block.rules child pending
        (.ok raw >>= settle child) = .ok resumed := by
      change resumeCaller r.context.block.rules child pending (settle child raw) = .ok resumed
      rw [resultEq]
      exact restart
    exact RunKeeps.ranAre (Qc := fun _ => True) spawn entered ⟨run, trivial⟩ resumeRaw
      (fun c _ => ⟨rfl, rfl, .inr ⟨rfl, running, .ok raw, c, entered, rfl, rfl, rfl⟩⟩) tail

/-- **A run that keeps one call names it**: some run whose calls at its own level are exactly one
item, and that item satisfies `P`. -/
theorem RunKeeps.single {r : Frame.Running} {e : Except Fault Frame.Exit}
    {P : CallView.Call → List CallView.Item → Prop}
    (h : RunKeeps r e (CallView.CallsAre · [P])) :
    ∃ t : Frame.Run r (.exit e), ∃ made inside after,
      CallView.calls (CallView.tried t) = [.call made inside after] ∧ P made inside := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  generalize CallView.calls (CallView.tried t) = L at ht
  cases L with
  | nil => exact ht.elim
  | cons i L => cases i with
    | step => exact ht.elim
    | call made inside after => cases L with
      | nil => exact ⟨made, inside, after, rfl, ht.1⟩
      | cons j L => cases j <;> exact ht.2.elim

/-- **The call item of a child spawned in `ctx`**: a call made in `ctx` with the child's message,
whose item is the child's (`CallItemOf`). -/
def ChildCall (ctx : CallContext) (child : Frame) (made : CallView.Call)
    (inside : List CallView.Item) : Prop :=
  made.caller = some ctx ∧ made.message = child.message ∧ CallItemOf child made inside

/-- **A call whose callee ran and settled comes first** in a stretch: a child entered to run
`run`, settled to `result`, and resumed the caller, then the stretch after it; the call is the
child's (`ChildCall`). -/
theorem ReachKeeps.settledRan {r : Frame.Running} {child : Frame} {pending : Pending} {pc : Nat}
    {running : Frame.Running} {raw : Frame.Exit} {result : Frame.Result} {resumed : Frame.State}
    {Ps : List (CallView.Call → List CallView.Item → Prop)} {P : Frame.Running → Prop}
    (spawn : step r = .ok (.spawn child pending pc)) (entered : enter child = .run running)
    (run : Frame.Run running (.exit (.ok raw))) (settled : settle child raw = .ok result)
    (restart : resumeCaller r.context.block.rules child pending (.ok result) = .ok resumed)
    (tail : ReachKeeps ⟨pc, r.context, resumed⟩ (CallView.CallsAre · Ps) P) :
    ReachKeeps r (CallView.CallsAre · (ChildCall r.context child :: Ps)) P := by
  have restartRaw : resumeCaller r.context.block.rules child pending
      (.ok raw >>= settle child) = .ok resumed := by
    change resumeCaller r.context.block.rules child pending (settle child raw) = .ok resumed
    rw [settled]
    exact restart
  exact ReachKeeps.ranAre (Qc := fun _ => True) spawn entered ⟨run, trivial⟩ restartRaw
    (fun c _ => ⟨rfl, rfl, .inr ⟨rfl, running, .ok raw, c, entered, rfl, rfl, rfl⟩⟩) tail

end Blanc.Lift
