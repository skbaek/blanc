import Blanc.Nitro.Check.Shows

/-!
# The programs follow the rule

`Follows` compares a part of an instruction in the programs with the same part in the rule for a
step. One statement serves both directions. For an attacker's proof it says that whatever the
programs accept is right, and for the honest proof also that they accept.
-/

namespace Blanc.Nitro.Check

open Jaune

/-- Whose proof is being read, and what is known of hashes. -/
structure Mode where
  /-- The proof is that of an honest party. -/
  honest : Prop
  /-- The strings of the starting machine and the openings that the proof compares. -/
  strings : Bytes → Prop
  /-- Only the converse direction must rule out openings of empty stacks and leaves. -/
  clear : ¬ honest → NoZero strings
  /-- The supplied hashes are compared with openings, never with an empty stack or leaf. -/
  supplied : Bytes → Prop
  binding : ¬ honest → NoCollision (fun s => strings s ∨ supplied s)
  /-- Those of them that the machine itself is hashed from. -/
  own : Bytes → Prop
  own_le : ∀ string, own string → strings string
  /-- Indirect calls compare two function type hashes even for an honest proof. -/
  own_apart : NoCollision (fun string => own string ∧ TypeString string)
  /-- What is known of a string that a SHA-256 hash was compared for. -/
  sha256 : Bytes → Prop
  /-- What is known of an input that the point evaluation precompile accepted. -/
  points : Bytes → Prop

/-- Opening the machine needs only the part of binding that concerns the machine and proof. -/
theorem Mode.apart (mode : Mode) (notHonest : ¬ mode.honest) : NoCollision mode.strings :=
  fun a b ha hb => mode.binding notHonest a b (.inl ha) (.inl hb)

/-- What the premises say of the strings that a proof has compared so far. -/
structure Mode.Knows (mode : Mode) (proof : Proof) : Prop where
  opened : ∀ string ∈ proof.opened, mode.strings string
  sha256 : ∀ string ∈ proof.sha256, mode.sha256 string
  points : ∀ input ∈ proof.points, mode.points input

/-- The strings compared so far are known. This is not asked of an honest proof. -/
def Mode.Fair (mode : Mode) (proof : Proof) : Prop := ¬ mode.honest → mode.Knows proof

/-- Everything that was compared before is still noted. -/
structure Proof.Kept (before after : Proof) : Prop where
  opened : before.opened ⊆ after.opened
  sha256 : before.sha256 ⊆ after.sha256
  points : before.points ⊆ after.points

theorem Proof.Kept.refl (proof : Proof) : proof.Kept proof :=
  ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩

theorem Proof.Kept.trans {first second third : Proof} (h : first.Kept second)
    (h' : second.Kept third) : first.Kept third :=
  ⟨h.opened.trans h'.opened, h.sha256.trans h'.sha256, h.points.trans h'.points⟩

/-- If everything is known in the end, it was known before. -/
theorem Mode.Fair.before {mode : Mode} {before after : Proof} (fair : mode.Fair after)
    (kept : before.Kept after) : mode.Fair before := fun no =>
  ⟨fun _ h => (fair no).opened _ (kept.opened h), fun _ h => (fair no).sha256 _ (kept.sha256 h),
    fun _ h => (fair no).points _ (kept.points h)⟩

/-- The two results are of the same kind. If they are values, `good` holds of them and of what is
left, and otherwise the view still shows the machine. -/
def Matches {α β : Type} (good : α → β → Shown → Running → Prop) :
    Except Halt α → Shown → Except Halt β → Running → Prop
  | .ok a, shown, .ok b, state => good a b shown state
  | .error halt, shown, .error halt', state => halt = halt' ∧ shown.view.Shows state
  | _, _, _, _ => False

/-- From `before`, wherever the rule is defined, the programs give what matches it, or they give
nothing and the proof is not honest. -/
def Follows {α β : Type} (mode : Mode) (before : Shown → Running → Prop) (run : Run α)
    (rule : Execution β) (good : α → β → Shown → Running → Prop) : Prop :=
  ∀ shown state, before shown state → ∀ result after, rule.run.run state = some (result, after) →
    match run.run.run shown with
    | none => ¬ mode.honest
    | some (answer, shown') => mode.Fair shown'.proof → Matches good answer shown' result after

/-! ## Strings are only added -/

/-- A read of the proof keeps the strings that were compared before. -/
def Reading.Grows {α : Type} (part : Reading α) : Prop :=
  ∀ proof value proof', part proof = some (value, proof') → proof.Kept proof'

/-- A part of an instruction keeps the strings that were compared before. -/
def Run.Grows {α : Type} (part : Run α) : Prop :=
  ∀ shown answer shown', part.run.run shown = some (answer, shown') →
    shown.proof.Kept shown'.proof

namespace Reading.Grows

variable {α β : Type}

theorem pure {value : α} : Grows (pure value) := by
  rintro proof _ _ ⟨⟩
  exact .refl _

theorem bind {part : Reading α} {next : α → Reading β} (first : Grows part)
    (rest : ∀ value, Grows (next value)) : Grows (part >>= next) := by
  intro proof value proof' ran
  obtain ⟨⟨middle, proof''⟩, one, two⟩ := Option.bind_eq_some_iff.mp ran
  exact (first _ _ _ one).trans (rest _ _ _ _ two)

theorem refuse : Grows (refuse : Reading α) := by rintro _ _ _ ⟨⟩

theorem require {holds : Prop} [Decidable holds] : Grows (require holds) := by
  unfold Reading.require
  split
  · exact pure
  · exact refuse

theorem orRefuse {x : Option α} : Grows (orRefuse x) := by
  cases x with
  | none => exact refuse
  | some _ => exact pure

theorem take {size : Nat} : Grows (take size) := by
  intro proof value proof' ran
  unfold Reading.take at ran
  split at ran <;> cases ran
  exact ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩

theorem remaining : Grows remaining := by
  rintro proof _ _ ⟨⟩
  exact ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩

theorem modify {change : Proof → Proof} (keeps : ∀ proof : Proof, proof.Kept (change proof)) :
    Grows (modify change) := by
  rintro proof _ _ ⟨⟩
  exact keeps proof

theorem number {size : Nat} : Grows (number size) := take.bind fun _ => pure
theorem word : Grows word := take.bind fun _ => pure
theorem index : Grows index := number.bind fun _ => pure

theorem many {item : Reading α} (one : Grows item) : ∀ count, Grows (many item count)
  | 0 => pure
  | count + 1 => one.bind fun _ => (many one count).bind fun _ => pure

theorem note {shown : Commitment} : Grows (note shown) := by
  rintro proof _ _ ⟨⟩
  exact ⟨List.subset_append_left _ _, List.Subset.refl _, List.Subset.refl _⟩

theorem folded {layers : Nat} : Grows (folded layers) :=
  modify fun _ => ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩

theorem counted {values : Nat} : Grows (counted values) :=
  modify fun _ => ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩

theorem compare {shown : Commitment} {expected : Bytes} : Grows (compare shown expected) :=
  require.bind fun _ => note

theorem path : Grows path := number.bind fun count => many word count

theorem openLeaf {tag : String} {index : Nat} {leaf : Commitment} {root : Hash32} :
    Grows (openLeaf tag index leaf root) :=
  path.bind fun _ => orRefuse.bind fun _ => folded.bind fun _ => compare.bind fun _ => pure

theorem value : Grows value := number.bind fun _ => require.bind fun _ => word.bind fun _ => pure

theorem variableAt {root : Hash32} {index : Nat} : Grows (Reading.variable root index) :=
  value.bind fun _ => openLeaf.bind fun _ => pure

end Reading.Grows

namespace Run.Grows

variable {α β : Type}

theorem pure {value : α} : Grows (pure value) := by
  rintro proof _ _ ⟨⟩
  exact .refl _

theorem throw {halt : Halt} : Grows (throw halt : Run α) := by
  rintro proof _ _ ⟨⟩
  exact .refl _

theorem trap : Grows (trap : Run α) := throw

theorem refuse : Grows (refuse : Run α) := by rintro _ _ _ ⟨⟩

theorem get : Grows (get : Run Shown) := by
  rintro proof _ _ ⟨⟩
  exact .refl _

theorem set {shown : Shown} {part : Unit → Run α} (rest : Grows (part ())) :
    ∀ before : Shown, before.proof.Kept shown.proof →
      ∀ answer after, ((MonadStateOf.set shown : Run Unit) >>= part).run.run before =
        some (answer, after) → before.proof.Kept after.proof :=
  fun _ le _ _ ran => le.trans (rest _ _ _ ran)

theorem bind {part : Run α} {next : α → Run β} (first : Grows part)
    (rest : ∀ value, Grows (next value)) : Grows (part >>= next) := by
  intro shown answer shown' ran
  obtain ⟨⟨middle, between⟩, one, two⟩ := Option.bind_eq_some_iff.mp ran
  cases middle with
  | ok value => exact (first _ _ _ one).trans (rest _ _ _ _ two)
  | error halt =>
    cases two
    exact first _ _ _ one

theorem ite {holds : Prop} [Decidable holds] {one two : Run α} (h : Grows one) (h' : Grows two) :
    Grows (if holds then one else two) := by
  split
  · exact h
  · exact h'

theorem require {holds : Prop} [Decidable holds] : Grows (require holds) := ite pure refuse

theorem orRefuse {x : Option α} : Grows (orRefuse x) := by
  cases x with
  | none => exact refuse
  | some _ => exact pure

theorem read {part : Reading α} (keeps : Reading.Grows part) : Grows (read part) := by
  intro shown answer shown' ran
  change (Check.orRefuse (part shown.proof) >>= fun r => _).run.run shown = _ at ran
  cases h : part shown.proof with
  | none =>
    rw [h] at ran
    cases ran
  | some r =>
    rw [h] at ran
    cases ran
    exact keeps _ _ _ h

theorem modifyView {change : View → View} : Grows (modifyView change) := by
  rintro proof _ _ ⟨⟩
  exact .refl _

theorem push {value : RawValue} : Grows (push value) := modifyView

theorem goTo {pc : ProgramCounter} : Grows (goTo pc) := modifyView

theorem pop : Grows pop := by
  refine get.bind fun shown => ?_
  dsimp only
  split
  · exact refuse
  · exact modifyView.bind fun _ => pure

theorem popInteger {width : Width} : Grows (popInteger width) := pop.bind fun _ => orRefuse

theorem pushInteger {width : Width} {x : BitVec width.bits} : Grows (pushInteger width x) := by
  cases width <;> exact push

theorem frame : Grows frame := get.bind fun _ => orRefuse

theorem module : Grows module := get.bind fun _ => pure

end Run.Grows

/-! ## The rules of comparison -/

/-- Two parts run one after the other. -/
theorem run_bind_eq {α β : Type} (run : Run α) (next : α → Run β) (shown : Shown) :
    (run >>= next).run.run shown = (run.run.run shown).bind fun
      | (.ok a, shown) => (next a).run.run shown
      | (.error halt, shown) => some (.error halt, shown) := by
  change Option.bind _ _ = _
  congr 1
  funext r
  obtain ⟨_ | _, _⟩ := r <;> rfl

namespace Follows

variable {α β γ δ : Type} {mode : Mode} {before : Shown → Running → Prop}
  {good : α → β → Shown → Running → Prop} {good' : γ → δ → Shown → Running → Prop}

/-- One part after another. -/
theorem bind {run : Run α} {rule : Execution β} {next : α → Run γ} {next' : β → Execution δ}
    (first : Follows mode before run rule good)
    (rest : ∀ a b, Follows mode (good a b) (next a) (next' b) good')
    (grows : ∀ a, Run.Grows (next a)) : Follows mode before (run >>= next) (rule >>= next') good' := by
  intro shown state h result after ran
  obtain ⟨⟨middle, between⟩, one, two⟩ := Option.bind_eq_some_iff.mp ran
  have start := first shown state h middle between one
  rw [run_bind_eq]
  cases h : run.run.run shown with
  | none =>
    rw [h] at start
    exact start
  | some r =>
    obtain ⟨answer, shown'⟩ := r
    rw [h] at start
    cases answer with
    | error halt =>
      cases middle with
      | ok b => exact fun fair => (start fair).elim
      | error halt' =>
        cases two
        exact start
    | ok a =>
      dsimp only [Option.bind]
      have grown := grows a shown'
      cases h' : (next a).run.run shown' with
      | none =>
        intro honest
        have fair : mode.Fair shown'.proof := fun no => absurd honest no
        have := start fair
        cases middle with
        | ok b =>
          have := rest a b shown' between this result after two
          rw [h'] at this
          exact this honest
        | error halt => exact this
      | some r =>
        obtain ⟨answer, shown''⟩ := r
        intro fair
        have := start (fair.before (grown _ _ h'))
        cases middle with
        | ok b =>
          have := rest a b shown' between this result after two
          rw [h'] at this
          exact this fair
        | error halt => exact this.elim

theorem weaken {before' : Shown → Running → Prop} {run : Run α} {rule : Execution β}
    {weaker : α → β → Shown → Running → Prop} (h : Follows mode before run rule good)
    (pre : ∀ shown state, before' shown state → before shown state)
    (post : ∀ a b shown state, good a b shown state → weaker a b shown state) :
    Follows mode before' run rule weaker := by
  intro shown state start result after ran
  have := h shown state (pre _ _ start) result after ran
  split
  · rename_i none
    rwa [none] at this
  · rename_i answer shown' some
    rw [some] at this
    intro fair
    have := this fair
    cases answer <;> cases result <;> first
      | exact this
      | exact post _ _ _ _ this

theorem pure {a : α} {b : β} (h : ∀ shown state, before shown state → good a b shown state) :
    Follows mode before (pure a) (pure b) good := by
  rintro shown state start _ _ ⟨⟩
  exact fun _ => h _ _ start

/-- Both fail. -/
theorem fail (h : ∀ shown state, before shown state → shown.view.Shows state) :
    Follows mode before (trap : Run α) (Execution.fail : Execution β) good := by
  rintro shown state start _ _ ⟨⟩
  exact fun _ => ⟨rfl, h _ _ start⟩

/-- Nothing has to be shown where the rule is not defined. -/
theorem invalid {run : Run α} : Follows mode before run (Execution.invalid : Execution β) good := by
  rintro shown state start _ _ ⟨⟩

/-- A fact about where it starts may be used. -/
theorem assume {fact : Prop} {run : Run α} {rule : Execution β}
    (h : ∀ shown state, before shown state → fact) (rest : fact → Follows mode before run rule good) :
    Follows mode before run rule good :=
  fun shown state start => rest (h _ _ start) shown state start

/-- The rule takes a value that has to be there. -/
theorem orInvalid {x : Option δ} {run : Run α} {next : δ → Execution β}
    (rest : ∀ b, x = some b → Follows mode before run (next b) good) :
    Follows mode before run (Execution.orInvalid x >>= next) good := by
  cases x with
  | none => exact invalid
  | some b => exact rest b rfl

/-- The programs take a value that has to be there. -/
theorem orRefuse {x : Option γ} {next : γ → Run α} {rule : Execution β}
    (present : mode.honest → x.isSome) (rest : ∀ a, x = some a → Follows mode before (next a) rule good) :
    Follows mode before (Check.orRefuse x >>= next) rule good := by
  cases x with
  | none =>
    intro _ _ _ _ _ _ honest
    exact Bool.false_ne_true (present honest)
  | some a => exact rest a rfl

/-- The programs ask for something. -/
theorem require {holds : Prop} [Decidable holds] {next : Unit → Run α} {rule : Execution β}
    (true : mode.honest → holds) (rest : holds → Follows mode before (next ()) rule good) :
    Follows mode before (Check.require holds >>= next) rule good := by
  unfold Check.require
  split
  · exact rest ‹_›
  · intro _ _ _ _ _ _ honest
    exact ‹¬ holds› (true honest)

/-- The programs read the proof, and the rule does not. What they read is `value`. -/
theorem read {before' : Shown → Running → Prop} {part : Reading γ} {next : γ → Run α}
    {rule : Execution β} (value : γ)
    (reads : ∀ shown state, before shown state →
      match part shown.proof with
      | none => ¬ mode.honest
      | some (a, proof) => mode.Fair proof → a = value ∧ before' { shown with proof } state)
    (rest : Follows mode before' (next value) rule good) (grows : ∀ a, Run.Grows (next a)) :
    Follows mode before (Check.read part >>= next) rule good := by
  intro shown state start result after ran
  have here := reads shown state start
  have unfolded : (Check.read part >>= next).run.run shown =
      match part shown.proof with
      | none => none
      | some (a, proof) => (next a).run.run { shown with proof } := by
    change ((Check.orRefuse (part shown.proof) >>= fun r => _) >>= next).run.run shown = _
    cases part shown.proof <;> rfl
  rw [unfolded]
  cases h : part shown.proof with
  | none =>
    rw [h] at here
    exact here
  | some r =>
    obtain ⟨a, proof⟩ := r
    rw [h] at here
    dsimp only at here ⊢
    have grown := grows a { shown with proof }
    cases h' : (next a).run.run { shown with proof } with
    | none =>
      intro honest
      obtain ⟨rfl, start'⟩ := here fun no => absurd honest no
      have := rest _ _ start' _ _ ran
      rw [h'] at this
      exact this honest
    | some r =>
      obtain ⟨answer, shown'⟩ := r
      intro fair
      obtain ⟨rfl, start'⟩ := here (fair.before (grown _ _ h'))
      have := rest _ _ start' _ _ ran
      rw [h'] at this
      exact this fair

end Follows

/-- The place that the number of a place gives. -/
theorem place_number (pc : ProgramCounter) : place pc.number = pc := by
  have := pc.module.isLt
  have := pc.function.isLt
  have := pc.instruction.isLt
  obtain ⟨module, function, instruction⟩ := pc
  unfold place ProgramCounter.number
  dsimp only at *
  congr 1 <;> refine BitVec.eq_of_toNat_eq ?_ <;> rw [BitVec.toNat_ofNat] <;> omega

/-! ## What an instruction starts from -/

/-- The machine with another thread in the place of the one that runs. -/
def withActive (state : Running) (thread : Thread) : Running :=
  match state.recovery with
  | none => { state with main := thread }
  | some _ => { state with cothreads := thread :: state.cothreads.tail }

/-- The machine without the top `count` values. -/
def popped (state : Running) (count : Nat) : Running :=
  withActive state { state.active with values := state.active.values.drop count }

section withActive

variable {state : Running} {thread : Thread}

theorem active_withActive : (withActive state thread).active = thread := by
  unfold withActive
  cases h : state.recovery <;> (unfold Running.active; rfl)

theorem modules_withActive : (withActive state thread).modules = state.modules := by
  unfold withActive
  split <;> rfl

theorem pc_withActive : (withActive state thread).pc = state.pc := by
  unfold withActive
  split <;> rfl

theorem internal_withActive : (withActive state thread).internalStack = state.internalStack := by
  unfold withActive
  split <;> rfl

theorem withActive_withActive {thread' : Thread} :
    withActive (withActive state thread) thread' = withActive state thread' := by
  unfold withActive
  cases h : state.recovery <;> rfl

theorem withActive_active (h : state.recovery.isSome → state.cothreads ≠ []) :
    withActive state state.active = state := by
  obtain ⟨globalState, modules, pc, internal, main, cothreads, recovery⟩ := state
  cases recovery with
  | none => rfl
  | some place =>
    cases cothreads with
    | nil => exact absurd rfl (h rfl)
    | cons _ _ => rfl

theorem popped_zero (h : state.recovery.isSome → state.cothreads ≠ []) : popped state 0 = state :=
  withActive_active h

end withActive

theorem Others.Shows.withActive {others : Others} {state : Running} {thread : Thread}
    {hash : Thread → Commitment} (h : others.Shows state hash) :
    others.Shows (withActive state thread) hash := by
  obtain ⟨inactive, rest⟩ := h
  obtain ⟨globalState, modules, pc, internal, main, cothreads, recovery⟩ := state
  cases recovery <;> exact ⟨inactive, rest⟩

/-- The thread that runs has changed, and the shown part of it in the same way. -/
theorem View.Shows.withActive {view : View} {state : Running} (h : view.Shows state)
    {thread : Thread} {values : Window} {frames : Frames} (hv : values.Shows thread.values)
    (hf : frames.Shows thread.frames) :
    View.Shows { view with values, frames } (withActive state thread) where
  thread := by
    unfold Check.withActive
    split
    · exact h.thread
    · exact fun _ => List.cons_ne_nil _ _
  main := by
    unfold Check.withActive
    split
    · rename_i none
      exact fun some => absurd some (by dsimp only; rw [none]; exact Bool.false_ne_true)
    · exact h.main
  values := by rwa [active_withActive]
  otherValues := h.otherValues.withActive
  internal := by
    rw [internal_withActive]
    exact h.internal
  frames := by rwa [active_withActive]
  otherFrames := h.otherFrames.withActive
  globalState := by
    unfold Check.withActive
    split <;> exact h.globalState
  pc := h.pc.trans pc_withActive.symm
  recovery := by
    unfold Check.withActive
    split <;> exact h.recovery
  modules := by
    rw [modules_withActive]
    exact h.modules

/-- The leaves of the tree of modules. -/
def moduleLeaf (state : Running) : Nat → Commitment :=
  leafAt (state.modules.map Module.commitment)

/-- What is shown stands for the machine and for the module that runs. -/
structure Stands (shown : Shown) (state : Running) : Prop where
  view : shown.view.Shows state
  module : ∃ module, state.modules[state.pc.module.toNat]? = some module ∧
    shown.module.Shows module ∧
    shown.modulePath = beside "Module merkle tree:" (moduleLeaf state)
      (Nat.clog 2 state.modules.length) 0 state.pc.module.toNat

/-- What is shown after `count` values have been popped and nothing else has been done to `origin`,
which is the machine set to go on with the next instruction. -/
structure Popped (mode : Mode) (origin : Running) (extra : Bytes) (count : Nat) (shown : Shown)
    (state : Running) : Prop where
  stands : Stands shown state
  state : state = popped origin count
  /-- An honest proof shows three values, or all. -/
  enough : mode.honest →
    min 3 origin.active.values.length ≤ count + shown.view.values.shown.length
  /-- An honest proof shows a frame, if there is one. -/
  frame : mode.honest → shown.view.frames.top = none → origin.active.frames = []
  /-- An honest proof shows an internal value, if there is one. -/
  internal : mode.honest → min 1 origin.internalStack.length ≤ shown.view.internal.shown.length
  /-- What is left of an honest proof. -/
  extra : mode.honest → shown.proof.rest = extra

/-- What an instruction has to leave. -/
def Done {α β : Type} (_ : α) (_ : β) (shown : Shown) (state : Running) : Prop :=
  shown.view.Shows state

theorem thread_run (state : Running) :
    Execution.thread.run.run state = some (.ok state.active, state) := rfl

theorem setThread_run (state : Running) (thread : Thread) :
    (Execution.setThread thread).run.run state = some (.ok (), withActive state thread) := by
  obtain ⟨globalState, modules, pc, internal, main, cothreads, recovery⟩ := state
  cases recovery <;> rfl

section Primitives

variable {mode : Mode} {origin : Running} {extra : Bytes} {count : Nat}

private theorem run_bind {α β : Type} {rule : Execution α} {next : α → Execution β}
    {state after : Running} {a : α} (h : rule.run.run state = some (.ok a, after)) :
    (rule >>= next).run.run state = (next a).run.run after := by
  change Option.bind (rule.run.run state) _ = _
  rw [h]
  rfl

theorem Stands.withActive {shown : Shown} {state : Running} (h : Stands shown state) {thread : Thread}
    {values : Window} {frames : Frames} (hv : values.Shows thread.values)
    (hf : frames.Shows thread.frames) :
    Stands { shown with view := { shown.view with values, frames } }
      (Check.withActive state thread) := by
  refine ⟨h.view.withActive hv hf, ?_⟩
  unfold moduleLeaf
  rw [modules_withActive, pc_withActive]
  exact h.module

theorem follows_pop (few : count < 3) :
    Follows mode (Popped mode origin extra count) pop Execution.pop fun a b shown state =>
      a = raw b ∧ origin.active.values[count]? = some b ∧
        Popped mode origin extra (count + 1) shown state := by
  intro shown state h result after ran
  have thread := h.stands.view.thread
  have active : state.active.values = origin.active.values.drop count := by
    rw [h.state]
    unfold popped
    rw [active_withActive]
  have ran : (match state.active.values with
      | [] => Execution.invalid
      | top :: below => do
        Execution.setThread { state.active with values := below }
        return top : Execution Value).run.run state = some (result, after) :=
    (run_bind (thread_run state)).symm.trans ran
  obtain ⟨top, below, whole, shows, rest⟩ := h.stands.view.values
  have run : pop.run.run shown = match shown.view.values.shown with
      | [] => none
      | top :: rest => some (.ok top, { shown with view := { shown.view with
          values := { shown.view.values with shown := rest } } }) := by
    change (match shown.view.values.shown with
      | [] => Check.refuse
      | top :: rest => _ : Run RawValue).run.run shown = _
    split <;> rfl
  rw [run, shows]
  cases top with
  | nil =>
    intro honest
    have enough := h.enough honest
    rw [shows] at enough
    have none : origin.active.values.drop count = [] := by
      cases eq : state.active.values with
      | nil => rw [← active, eq]
      | cons a l =>
        have := congrArg List.length active
        rw [eq, List.length_drop, List.length_cons] at this
        simp only [List.map_nil, List.length_nil] at enough
        omega
    rw [active, none] at ran
    cases ran
  | cons value top =>
    intro _
    rw [whole] at ran
    have ran := (run_bind (setThread_run _ _)).symm.trans ran
    cases ran
    have split : origin.active.values.drop count = value :: (top ++ below) := active.symm.trans whole
    refine ⟨rfl, ?_, h.stands.withActive ⟨top, below, rfl, rfl, rest⟩ h.stands.view.frames, ?_, ?_,
      h.frame, h.internal, h.extra⟩
    · have := congrArg (·[0]?) split
      rwa [List.getElem?_drop] at this
    · rw [h.state]
      unfold popped
      rw [withActive_withActive, active_withActive, ← List.drop_drop, split]
      rfl
    · intro honest
      have := h.enough honest
      rw [shows] at this
      refine this.trans_eq ?_
      show count + (raw value :: top.map raw).length = count + 1 + (top.map raw).length
      rw [List.length_cons]
      omega

theorem raw_integer32 (x : BitVec 32) : (raw (.i32 x)).integer .w32 = some x := by
  have small : (raw (.i32 x)).content.toNat = x.toNat := raw_content (.i32 x)
  unfold RawValue.integer
  rw [ite_eq_left ⟨rfl, by rw [small]; exact x.isLt⟩, small]
  exact congrArg some (BitVec.ofNat_toNat _ _ |>.trans (BitVec.setWidth_eq _))

theorem raw_integer64 (x : BitVec 64) : (raw (.i64 x)).integer .w64 = some x := by
  have small : (raw (.i64 x)).content.toNat = x.toNat := raw_content (.i64 x)
  unfold RawValue.integer
  rw [ite_eq_left ⟨rfl, by rw [small]; exact x.isLt⟩, small]
  exact congrArg some (BitVec.ofNat_toNat _ _ |>.trans (BitVec.setWidth_eq _))

/-- An integer as a value. -/
def integerValue : (width : Width) → BitVec width.bits → Value
  | .w32, x => .i32 x
  | .w64, x => .i64 x

theorem follows_popInteger (few : count < 3) (width : Width) :
    Follows mode (Popped mode origin extra count) (popInteger width) (Execution.popInteger width)
      fun a b shown state => a = b ∧ origin.active.values[count]? = some (integerValue width b) ∧
        Popped mode origin extra (count + 1) shown state := by
  cases width <;>
  · refine (follows_pop few).bind (fun a b => ?_) fun _ => .orRefuse
    refine .assume (fact := a = raw b) (fun _ _ h => h.1) fun same => ?_
    subst same
    split
    · rename_i x
      first | rw [raw_integer32 x] | rw [raw_integer64 x]
      exact .pure fun _ _ h => ⟨rfl, h.2⟩
    · exact .invalid

theorem follows_push {before : Shown → Running → Prop} (start : ∀ shown state, before shown state →
    Stands shown state) {a : RawValue} {b : Value} (same : a = raw b) :
    Follows mode before (push a) (Execution.push b) fun _ _ => Stands := by
  intro shown state h result after ran
  have h := start _ _ h
  have ran : (Execution.setThread { state.active with values := b :: state.active.values }).run.run
      state = some (result, after) := (run_bind (thread_run state)).symm.trans ran
  rw [setThread_run] at ran
  cases ran
  intro _
  obtain ⟨top, below, whole, shows, rest⟩ := h.view.values
  exact h.withActive ⟨b :: top, below, congrArg (b :: ·) whole,
    by dsimp only; rw [same, shows]; rfl, rest⟩ h.view.frames

/-- The last thing that an instruction does is to push. -/
theorem follows_push_done {before : Shown → Running → Prop}
    (start : ∀ shown state, before shown state → Stands shown state) {a : RawValue} {b : Value}
    (same : a = raw b) : Follows mode before (push a) (Execution.push b) Done :=
  (follows_push start same).weaken (fun _ _ h => h) fun _ _ _ _ h => h.view

theorem frames_popped {shown : Shown} {state : Running}
    (h : Popped mode origin extra count shown state) : state.active.frames = origin.active.frames := by
  rw [h.state]
  unfold popped
  rw [active_withActive]

/-- The innermost frame, which the rule has found already. -/
theorem follows_frame_known {α β : Type} {innermost : Frame} {outer : List Frame}
    (eq : origin.active.frames = innermost :: outer) {next : RawFrame → Run α} {rule : Execution β}
    {good : α → β → Shown → Running → Prop}
    (rest : ∀ a, a.Shows innermost → Follows mode (fun shown state =>
      Popped mode origin extra count shown state ∧ shown.view.frames.top = some a) (next a) rule good) :
    Follows mode (Popped mode origin extra count) (frame >>= next) rule good := by
  intro shown state h result after ran
  have run : frame.run.run shown = shown.view.frames.top.map fun f => (.ok f, shown) := by
    change (Check.orRefuse shown.view.frames.top).run.run shown = _
    cases shown.view.frames.top <;> rfl
  rw [run_bind_eq, run]
  have frames := h.stands.view.frames
  rw [frames_popped h, eq] at frames
  unfold Frames.Shows at frames
  cases top : shown.view.frames.top with
  | none =>
    intro honest
    have := h.frame honest top
    rw [eq] at this
    cases this
  | some a =>
    rw [top] at frames
    obtain ⟨_, _, same, shows, -⟩ := frames
    cases same
    exact rest a shows shown state ⟨h, top⟩ result after ran

/-- The rule takes the thread that runs. -/
theorem follows_thread {α β : Type} {next : Thread → Execution β} {run : Run α}
    {good : α → β → Shown → Running → Prop}
    (rest : Follows mode (Popped mode origin extra count) run
      (next { origin.active with values := origin.active.values.drop count }) good) :
    Follows mode (Popped mode origin extra count) run (Execution.thread >>= next) good := by
  intro shown state h result after ran
  rw [run_bind (thread_run state)] at ran
  have active : state.active = { origin.active with values := origin.active.values.drop count } := by
    rw [h.state]
    exact active_withActive
  rw [active] at ran
  exact rest shown state h result after ran

/-- The innermost frame. -/
theorem follows_frame {α β : Type} {next : RawFrame → Run α} {next' : Frame → Execution β}
    {good : α → β → Shown → Running → Prop}
    (rest : ∀ a innermost outer, a.Shows innermost → origin.active.frames = innermost :: outer →
      Follows mode (Popped mode origin extra count) (next a) (next' innermost) good) :
    Follows mode (Popped mode origin extra count) (frame >>= next) (Execution.frame >>= next')
      good := by
  have whole : (Execution.frame >>= next') = (Execution.thread >>= fun thread =>
      Execution.orInvalid thread.frames.head? >>= next') := by
    unfold Execution.frame
    rw [bind_assoc]
  rw [whole]
  refine follows_thread (.orInvalid fun innermost head => ?_)
  obtain ⟨outer, eq⟩ := List.head?_eq_some_iff.mp head
  exact follows_frame_known eq fun a shows =>
    (rest a innermost outer shows eq).weaken (fun _ _ h => h.1) fun _ _ _ _ h => h

/-- The frames of the thread that runs change, and nothing else. -/
theorem follows_setFrames {before : Shown → Running → Prop} {change : Frames → Frames}
    {thread : Thread} (start : ∀ shown state, before shown state →
      Popped mode origin extra count shown state ∧ (change shown.view.frames).Shows thread.frames)
    (values : thread.values = origin.active.values.drop count) :
    Follows mode before
      (modifyView fun view => { view with frames := change view.frames })
      (Execution.setThread thread) fun _ _ => Stands := by
  intro shown state h result after ran
  obtain ⟨h, frames⟩ := start _ _ h
  rw [setThread_run] at ran
  cases ran
  intro _
  refine h.stands.withActive (values := shown.view.values) ?_ frames
  have := h.stands.view.values
  rwa [h.state, popped, active_withActive, ← values] at this

/-! ## Reading what the rule has -/

/-- A read gives `value` and leaves `left`, or it gives nothing and the proof is not honest. -/
def Yields {α : Type} (mode : Mode) (value : α) (left : Bytes) : Option (α × Proof) → Prop
  | none => ¬ mode.honest
  | some (a, proof) => mode.Fair proof → a = value ∧ (mode.honest → proof.rest = left)

theorem follows_read {α β γ : Type} {part : Reading γ} {next : γ → Run α} {rule : Execution β}
    {good : α → β → Shown → Running → Prop} {fact : View → Prop} {left : Bytes} (value : γ)
    (yields : ∀ proof, (mode.honest → proof.rest = extra) → Yields mode value left (part proof))
    (rest : Follows mode (fun shown state =>
      Popped mode origin left count shown state ∧ fact shown.view) (next value) rule good)
    (grows : ∀ a, Run.Grows (next a)) :
    Follows mode (fun shown state => Popped mode origin extra count shown state ∧ fact shown.view)
      (read part >>= next) rule good := by
  refine .read value (fun shown state h => ?_) rest grows
  have := yields shown.proof h.1.extra
  cases h' : part shown.proof with
  | none =>
    rw [h'] at this
    exact this
  | some r =>
    rw [h'] at this
    intro fair
    obtain ⟨same, left⟩ := this fair
    exact ⟨same, ⟨⟨h.1.stands.view, h.1.stands.module⟩, h.1.state, h.1.enough, h.1.frame, h.1.internal, left⟩, h.2⟩

/-- Counting the layers of a path changes nothing else. -/
theorem follows_folded {α β : Type} {layers : Nat} {next : Unit → Run α} {rule : Execution β}
    {good : α → β → Shown → Running → Prop} {fact : View → Prop}
    (rest : Follows mode (fun shown state =>
      Popped mode origin extra count shown state ∧ fact shown.view) (next ()) rule good)
    (grows : ∀ a, Run.Grows (next a)) :
    Follows mode (fun shown state => Popped mode origin extra count shown state ∧ fact shown.view)
      (read (.folded layers) >>= next) rule good :=
  follows_read () (fun _ honest _ => ⟨rfl, honest⟩) rest grows

end Primitives

end Blanc.Nitro.Check
