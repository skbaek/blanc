import Blanc.Nitro.Check.Parse

/-!
# More rules of comparison

Tests, failures and changes of the whole machine, for the instructions that work on more than the
values and the frames of the thread that runs.
-/

namespace Blanc.Nitro.Check

open Jaune

namespace Follows

variable {α β γ δ : Type} {mode : Mode} {before : Shown → Running → Prop}
  {good : α → β → Shown → Running → Prop}

/-- What the two start from may be named. -/
theorem named {run : Run α} {rule : Execution β}
    (rest : ∀ shown state, before shown state →
      Follows mode (fun shown' state' => before shown' state' ∧ shown' = shown ∧ state' = state)
        run rule good) : Follows mode before run rule good :=
  fun shown state h => rest shown state h shown state ⟨h, rfl, rfl⟩

/-- The programs look at the machine. -/
theorem get {next : Shown → Run α} {rule : Execution β} {shown : Shown}
    (named : ∀ shown' state', before shown' state' → shown' = shown)
    (rest : Follows mode before (next shown) rule good) :
    Follows mode before (get >>= next) rule good := by
  intro shown' state' h
  cases named _ _ h
  exact rest _ _ h

/-- The rule looks at the machine. -/
theorem getRule {run : Run α} {next : Running → Execution β} {state : Running}
    (named : ∀ shown' state', before shown' state' → state' = state)
    (rest : Follows mode before run (next state) good) :
    Follows mode before run (MonadState.get >>= next) good := by
  intro shown' state' h
  cases named _ _ h
  exact rest _ _ h

/-- Both fail, and what would come after does not matter. -/
theorem failBoth {run : Unit → Run α} {rule : Unit → Execution β}
    (shows : ∀ shown state, before shown state → shown.view.Shows state) :
    Follows mode before (trap >>= run) (Execution.fail >>= rule) good := by
  rintro shown state start _ _ ⟨⟩
  exact fun _ => ⟨rfl, shows _ _ start⟩

/-- Both fail in the same case. -/
theorem failIf {p q : Prop} [Decidable p] [Decidable q] {run : Unit → Run α}
    {rule : Unit → Execution β} (same : p ↔ q)
    (shows : ∀ shown state, before shown state → shown.view.Shows state)
    (rest : ¬ p → ¬ q → Follows mode before (run ()) (rule ()) good) :
    Follows mode before (if p then trap >>= run else run ())
      (if q then Execution.fail >>= rule else rule ()) good := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left (same.mp h)]
    exact .failBoth shows
  · rw [ite_eq_right h, ite_eq_right (mt same.mpr h)]
    exact rest h (mt same.mpr h)

/-- The programs go one of two ways. -/
theorem iteRun {p : Prop} [Decidable p] {one two : Run α} {rule : Execution β}
    (yes : p → Follows mode before one rule good) (no : ¬ p → Follows mode before two rule good) :
    Follows mode before (if p then one else two) rule good := by
  split
  · exact yes ‹_›
  · exact no ‹_›

/-- The rule goes one of two ways. -/
theorem iteRule {p : Prop} [Decidable p] {run : Run α} {one two : Execution β}
    (yes : p → Follows mode before run one good) (no : ¬ p → Follows mode before run two good) :
    Follows mode before run (if p then one else two) good := by
  split
  · exact yes ‹_›
  · exact no ‹_›

/-- The last thing is to put another machine in place. -/
theorem set {change : View → View} {new : Running}
    (shows : ∀ shown state, before shown state → (change shown.view).Shows new) :
    Follows mode before (modifyView change) (MonadStateOf.set new : Execution Unit) Done := by
  rintro shown state start _ _ ⟨⟩
  exact fun _ => shows _ _ start

end Follows

variable {mode : Mode} {state : Running} {extra : Bytes}

/-- At the start of an instruction the machine is the one of the statement. -/
theorem follows_start (standing : Standing mode state) {α β : Type} {run : Run α} {rule : Execution β}
    {good : α → β → Shown → Running → Prop}
    (rest : ∀ shown, shown.view.Shows state →
      Follows mode (fun shown' state' => Popped mode state extra 0 shown' state' ∧
        shown' = shown ∧ state' = state) run rule good) :
    Follows mode (Popped mode state extra 0) run rule good := by
  refine .named fun shown now h => ?_
  have same : now = state := h.state.trans (popped_zero standing.thread)
  subst same
  exact rest shown h.stands.view

/-- The last thing is to push, where the view is all that is known. -/
theorem follows_push_view {before : Shown → Running → Prop} (start : ∀ shown state,
    before shown state → shown.view.Shows state) {a : RawValue} {b : Value} (same : a = raw b) :
    Follows mode before (push a) (Execution.push b) Done := by
  intro shown state h result after ran
  have h := start _ _ h
  change (Execution.setThread { state.active with values := b :: state.active.values }).run.run
    state = _ at ran
  rw [setThread_run] at ran
  cases ran
  intro _
  obtain ⟨top, below, whole, shows, rest⟩ := h.values
  exact h.withActive (frames := shown.view.frames) ⟨b :: top, below, congrArg (b :: ·) whole,
    by dsimp only; rw [same, shows]; rfl, rest⟩ h.frames

/-- A sum that the rule takes too. -/
theorem follows_sum {α β : Type} {before : Shown → Running → Prop} {a b : Index}
    {next : Index → Run α} {next' : Index → Execution β} {good : α → β → Shown → Running → Prop}
    (rest : a.toNat + b.toNat < 2 ^ 32 → Follows mode before (next (a + b)) (next' (a + b)) good) :
    Follows mode before (addIndex a b >>= next) (Execution.addIndex a b >>= next') good := by
  unfold addIndex Execution.addIndex require
  by_cases small : a.toNat + b.toNat < 2 ^ 32
  · rw [ite_eq_left small, ite_eq_left small]
    exact rest small
  · rw [ite_eq_right small, ite_eq_right small]
    exact .invalid

/-! ## Reads whose value the rule does not have -/

/-- A read asks for something. -/
theorem Gives.ask {β : Type} {holds : Prop} [Decidable holds] {next : Unit → Reading β}
    {good : β → Proof → Prop} {proof : Proof} (true : mode.honest → holds)
    (rest : holds → Gives mode good (next () proof)) :
    Gives mode good ((Reading.require holds >>= next) proof) := by
  unfold Reading.require
  split
  · exact rest ‹_›
  · exact fun honest => ‹¬ holds› (true honest)

/-- The byte in front of a preimage or a message is zero in an honest proof. -/
theorem gives_zero {body : Bytes} {proof : Proof}
    (honest : mode.honest → proof.rest = (number 1 0).bytes ++ body) :
    Gives mode (fun byte proof' => mode.honest → byte = 0 ∧ proof'.rest = body)
      (Reading.number 1 proof) := by
  by_cases mine : mode.honest
  · obtain ⟨proof', ran, rest⟩ := Reads.number (size := 1) (value := 0) (by decide) proof body
      (honest mine)
    rw [ran]
    exact fun _ _ => ⟨rfl, rest⟩
  · cases Reading.number 1 proof with
    | none => exact mine
    | some _ => exact fun _ h => absurd h mine

end Blanc.Nitro.Check
