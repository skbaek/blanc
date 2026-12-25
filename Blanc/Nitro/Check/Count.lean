import Blanc.Nitro.Check.Model

/-!
# What the check repeats

The counters of `Checked` bound how often a program goes through its loops. Every layer of a Merkle
path is 32 bytes of the proof, and no path is hashed more than twice. So sixteen times the number of
layers hashed is at most the number of bytes read, where the path of the module that runs, which is
read before the instruction, is counted on its own (`Costs.run`).
-/

namespace Blanc.Nitro.Check

open Jaune

/-- What happens to the counters from one proof to another. Sixteen units are paid for each layer
that is hashed, one is earned for each byte read, `paid` is there at the start and `kept` is left
at the end. -/
structure Proof.Spent (quiet : Prop) (paid kept : Nat) (before after : Proof) : Prop where
  folds : 16 * after.folds + kept + before.taken ≤ 16 * before.folds + after.taken + paid
  /-- What is counted as read is no longer there. -/
  rest : after.taken + after.rest.length ≤ before.taken + before.rest.length
  values : after.values = before.values
  /-- Only a read of a message asks the Bridge. -/
  questions : quiet → after.questions = before.questions

theorem Proof.Spent.same {quiet : Prop} (paid : Nat) (proof : Proof) : proof.Spent quiet paid paid proof :=
  ⟨Nat.add_le_add_right (Nat.le_of_eq (Nat.add_right_comm _ _ _)) 0 |>.trans (by omega),
    Nat.le_refl _, rfl, fun _ => rfl⟩

theorem Proof.Spent.trans {quiet : Prop} {paid kept left : Nat} {first second third : Proof}
    (h : first.Spent quiet paid kept second) (h' : second.Spent quiet kept left third) :
    first.Spent quiet paid left third :=
  ⟨by have := h.folds; have := h'.folds; omega, h'.rest.trans h.rest, h'.values.trans h.values,
    fun mine => (h'.questions mine).trans (h.questions mine)⟩

theorem Proof.Spent.more {quiet : Prop} {paid kept paid' kept' : Nat} {first second : Proof}
    (h : first.Spent quiet paid kept second) (le : paid + kept' ≤ paid' + kept) :
    first.Spent quiet paid' kept' second :=
  ⟨by have := h.folds; omega, h.rest, h.values, h.questions⟩

/-- A read of the proof that starts with `paid` and leaves `kept`. -/
def Reading.Costs {α : Type} (quiet : Prop) (paid : Nat) (kept : α → Nat) (part : Reading α) : Prop :=
  ∀ proof a proof', part proof = some (a, proof') → proof.Spent quiet paid (kept a) proof'

namespace Reading.Costs

variable {quiet : Prop} {α β : Type} {paid : Nat} {kept : α → Nat}

theorem more {paid' : Nat} {kept' : α → Nat} {part : Reading α} (h : Costs quiet paid kept part)
    (le : ∀ a, paid + kept' a ≤ paid' + kept a) : Costs quiet paid' kept' part :=
  fun _ _ _ ran => (h _ _ _ ran).more (le _)

theorem pure {a : α} (le : kept a ≤ paid) : Costs quiet paid kept (pure a) := by
  rintro proof _ _ ⟨⟩
  exact (Proof.Spent.same paid proof).more (Nat.add_le_add_left le _)

/-- One after another, where the second starts with `spare`. -/
theorem bind {part : Reading α} {next : α → Reading β} {left : β → Nat} {total : Nat}
    {spare : α → Nat} (first : Costs quiet paid kept part) (rest : ∀ a, Costs quiet (spare a) left (next a))
    (le : ∀ a, paid + spare a ≤ total + kept a := by intros; (try dsimp only); omega) :
    Costs quiet total left (part >>= next) := by
  intro proof b proof' ran
  obtain ⟨⟨a, between⟩, one, two⟩ := Option.bind_eq_some_iff.mp ran
  exact ((first _ _ _ one).more (le a)).trans (rest _ _ _ _ two)

/-- After a part that neither hashes a path nor gives one. -/
theorem next {part : Reading α} {next : α → Reading β} {kept' : β → Nat} {spare : Nat}
    (first : Costs quiet 0 (fun _ => 0) part) (rest : ∀ a, Costs quiet spare kept' (next a)) :
    Costs quiet spare kept' (part >>= next) :=
  bind (spare := fun _ => spare) first rest fun _ => Nat.le_of_eq (Nat.add_comm _ _)

theorem refuse : Costs quiet paid kept (refuse : Reading α) := by rintro _ _ _ ⟨⟩

theorem ite {holds : Prop} [Decidable holds] {one two : Reading α} (h : Costs quiet paid kept one)
    (h' : Costs quiet paid kept two) : Costs quiet paid kept (if holds then one else two) := by
  split
  · exact h
  · exact h'

theorem require {holds : Prop} [Decidable holds] : Costs quiet 0 (fun _ => 0) (require holds) :=
  ite (pure (Nat.le_refl _)) refuse

theorem orRefuse {x : Option α} : Costs quiet 0 (fun _ => 0) (orRefuse x) := by
  cases x with
  | none => exact refuse
  | some _ => exact pure (Nat.le_refl _)

theorem take {size : Nat} : Costs quiet 0 (fun _ => size) (take size) := by
  intro proof _ _ ran
  unfold Reading.take at ran
  split at ran
  · rename_i enough
    cases ran
    exact ⟨by dsimp only; omega, by dsimp only; rw [List.length_drop]; omega, rfl, fun _ => rfl⟩
  · cases ran

theorem remaining : Costs quiet 0 (fun _ => 0) remaining := by
  rintro proof _ _ ⟨⟩
  exact ⟨by dsimp only; omega, by dsimp only [List.length_nil]; omega, rfl, fun _ => rfl⟩

theorem number {size : Nat} : Costs quiet 0 (fun _ => 0) (number size) :=
  take.bind (spare := fun _ => 0) fun _ => pure (Nat.zero_le _)

theorem word : Costs quiet 0 (fun _ => 32) word :=
  take.bind (spare := fun _ => 32) fun _ => pure (Nat.le_refl _)

/-- A word whose bytes pay for nothing. -/
theorem word' : Costs quiet 0 (fun _ => 0) Reading.word := word.more fun _ => Nat.zero_le _

theorem index : Costs quiet 0 (fun _ => 0) index := number.next fun _ => pure (Nat.le_refl _)

theorem note {shown : Commitment} : Costs quiet 0 (fun _ => 0) (note shown) := by
  rintro proof _ _ ⟨⟩
  exact ⟨by dsimp only; omega, Nat.le_refl _, rfl, fun _ => rfl⟩

theorem compare {shown : Commitment} {expected : Bytes} :
    Costs quiet 0 (fun _ => 0) (compare shown expected) := require.next fun _ => note

theorem folded {layers : Nat} : Costs quiet (16 * layers) (fun _ => 0) (folded layers) := by
  rintro proof _ _ ⟨⟩
  exact ⟨by dsimp only; omega, Nat.le_refl _, rfl, fun _ => rfl⟩

theorem noteSha256 {bytes : Bytes} : Costs quiet 0 (fun _ => 0)
    (modify fun proof => { proof with sha256 := bytes :: proof.sha256 } : Reading Unit) := by
  rintro proof _ _ ⟨⟩
  exact ⟨by dsimp only; omega, Nat.le_refl _, rfl, fun _ => rfl⟩

theorem notePoints {bytes : Bytes} : Costs quiet 0 (fun _ => 0)
    (modify fun proof => { proof with points := bytes :: proof.points } : Reading Unit) := by
  rintro proof _ _ ⟨⟩
  exact ⟨by dsimp only; omega, Nat.le_refl _, rfl, fun _ => rfl⟩

theorem words : ∀ count, Costs quiet 0 (fun path => 32 * path.length) (many Reading.word count)
  | 0 => pure (Nat.le_refl _)
  | count + 1 => word.bind (spare := fun _ => 32) fun _ =>
    (words count).bind (spare := fun path => 32 * path.length + 32) fun _ => pure (by
      rw [List.length_cons]
      omega)

theorem many {item : Reading α} (one : Costs quiet 0 (fun _ => 0) item) :
    ∀ count, Costs quiet 0 (fun _ => 0) (many item count)
  | 0 => pure (Nat.le_refl _)
  | count + 1 => one.next fun _ => (many one count).next fun _ => pure (Nat.le_refl _)

theorem path : Costs quiet 0 (fun path => 32 * path.length) path := number.next fun count => words count

/-- A path that has been hashed once can be hashed once more. -/
theorem openLeaf {tag : String} {index : Nat} {leaf : Commitment} {root : Hash32} :
    Costs quiet 0 (fun path => 16 * path.length) (openLeaf tag index leaf root) :=
  path.bind (spare := fun shown => 32 * shown.length) fun shown => orRefuse.next fun _ =>
    folded.bind (spare := fun _ => 16 * shown.length) fun _ => compare.next fun _ =>
      pure (Nat.le_refl _)

/-- A path that is hashed only once. -/
theorem openLeaf' {tag : String} {index : Nat} {leaf : Commitment} {root : Hash32} :
    Costs quiet 0 (fun _ => 0) (Check.openLeaf tag index leaf root) := openLeaf.more fun _ => Nat.zero_le _

theorem value : Costs quiet 0 (fun _ => 0) value :=
  number.next fun _ => require.next fun _ => word'.next fun _ => pure (Nat.le_refl _)

/-! ## The parts of an instruction -/

theorem variableAt {root : Hash32} {index : Nat} :
    Costs quiet 0 (fun r => 16 * r.2.length) (Reading.variable root index) :=
  value.next fun _ => openLeaf.bind (spare := fun path => 16 * path.length) fun _ =>
    pure (Nat.le_refl _)

theorem leaf {root : Hash32} {position : Nat} :
    Costs quiet 0 (fun r => 16 * r.2.length) (leaf root position) :=
  (take.more (kept' := fun _ => 0) fun _ => Nat.zero_le _).next fun _ =>
    openLeaf.bind (spare := fun path => 16 * path.length) fun _ => pure (Nat.le_refl _)

theorem putLeaf {position : Nat} {content : Bytes} {path : List Hash32} :
    Costs quiet (16 * path.length) (fun _ => 0) (putLeaf position content path) :=
  orRefuse.next fun _ => folded.bind (spare := fun _ => 0) fun _ => note.next fun _ =>
    pure (Nat.le_refl _)

theorem memory {root : Hash32} {address size : Nat} :
    Costs quiet 0 (fun _ => 0) (memory root address size) :=
  leaf.bind (spare := fun _ => 0) fun _ => ite (pure (Nat.le_refl _))
    (leaf.bind (spare := fun _ => 0) fun _ => pure (Nat.le_refl _))

theorem write {root : Hash32} {address : Nat} {bytes : Bytes} :
    Costs quiet 0 (fun _ => 0) (write root address bytes) :=
  leaf.bind (spare := fun r => 16 * r.2.length) fun _ => putLeaf.bind (spare := fun _ => 0) fun _ =>
    ite (pure (Nat.le_refl _))
      (leaf.bind (spare := fun r => 16 * r.2.length) fun _ => putLeaf)

/-- Go through a read that hashes no path. -/
macro "reading_costs" : tactic => `(tactic| repeat' first
  | with_reducible exact Reading.Costs.pure (Nat.le_refl _)
  | with_reducible exact Reading.Costs.refuse
  | with_reducible exact Reading.Costs.require
  | with_reducible exact Reading.Costs.orRefuse
  | with_reducible exact Reading.Costs.remaining
  | with_reducible exact Reading.Costs.number
  | with_reducible exact Reading.Costs.word'
  | with_reducible exact Reading.Costs.index
  | with_reducible exact Reading.Costs.compare
  | with_reducible exact Reading.Costs.value
  | with_reducible exact Reading.Costs.openLeaf'
  | with_reducible exact Reading.Costs.take.more fun _ => Nat.zero_le _
  | exact Reading.Costs.noteSha256
  | exact Reading.Costs.notePoints
  | with_reducible apply Reading.Costs.ite
  | with_reducible refine Reading.Costs.next ?_ fun _ => ?_
  | split)

theorem module : Costs quiet 0 (fun _ => 0) module := by
  unfold Reading.module
  reading_costs

theorem globalState {hash : Hash32} : Costs quiet 0 (fun _ => 0) (globalState hash) := by
  unfold Reading.globalState
  reading_costs

theorem preimage {kind offset : Nat} {hash : Bytes} :
    Costs quiet 0 (fun _ => 0) (preimage kind offset hash) := by
  unfold Reading.preimage
  reading_costs

theorem message {setting : Setting} {inbox : Inbox} {index offset : Nat} (asks : ¬ quiet) :
    Costs quiet 0 (fun _ => 0) (message setting inbox index offset) :=
  remaining.next fun _ => require.next fun _ => compare.next fun _ =>
    next (by
      rintro proof _ _ ⟨⟩
      exact ⟨by dsimp only; omega, Nat.le_refl _, rfl, fun mine => absurd mine asks⟩)
      fun _ => pure (Nat.le_refl _)

theorem popOther {others : Others} : Costs quiet 0 (fun _ => 0) (popOther others) := by
  unfold Reading.popOther
  reading_costs

theorem element {elements : Hash32} {index : Nat} :
    Costs quiet 0 (fun _ => 0) (element elements index) := by
  unfold Reading.element
  reading_costs

theorem table {argument tables : Hash32} : Costs quiet 0 (fun _ => 0) (table argument tables) :=
  number.next fun _ => word'.next fun _ => (take.more fun _ => Nat.zero_le _).next fun _ =>
    number.next fun _ => word'.next fun _ =>
      path.bind (spare := fun shown => 32 * shown.length) fun _ => compare.next fun _ =>
        orRefuse.next fun _ => folded.bind (spare := fun _ => 0) fun _ => compare.next fun _ =>
          pure (Nat.le_refl _)

/-- Both paths can be hashed once more. -/
theorem last {root : Hash32} : Costs quiet 0
    (fun r => 16 * r.2.1.length + 16 * (r.2.2.getD []).length) (last root) :=
  module.next fun _ => number.next fun _ =>
    openLeaf.bind (spare := fun path => 16 * path.length) fun shown =>
      ite (require.next fun _ => pure (Nat.le_refl _))
        (openLeaf.bind (spare := fun next => 16 * shown.length + 16 * next.length) fun _ =>
          pure (Nat.le_refl _))

theorem instructions : Costs quiet 0 (fun _ => 0) instructions := by
  unfold Reading.instructions
  exact number.next fun count => many (by reading_costs) count

theorem instruction {pc : ProgramCounter} {root : Hash32} :
    Costs quiet 0 (fun _ => 0) (instruction pc root) :=
  instructions.next fun _ => path.bind (spare := fun one => 32 * one.length) fun one =>
    path.bind (spare := fun two => 32 * one.length + 32 * two.length) fun two =>
      orRefuse.next fun _ => orRefuse.next fun _ => folded.bind (spare := fun _ => 0) fun _ =>
        compare.next fun _ => orRefuse

end Reading.Costs

/-- What is left when an instruction goes on. -/
def keptAfter {α : Type} (kept : α → Nat) : Except Halt α → Nat
  | .ok a => kept a
  | .error _ => 0

/-- A part of an instruction that starts with `paid` and leaves `kept`, where the path of the
module that runs has `layers` layers. -/
def Run.Costs {α : Type} (quiet : Prop) (layers paid : Nat) (kept : α → Nat) (part : Run α) : Prop :=
  ∀ shown answer shown', shown.modulePath.length = layers →
    part.run.run shown = some (answer, shown') → shown'.modulePath.length = layers ∧
      shown.proof.Spent quiet paid (keptAfter kept answer) shown'.proof

namespace Run.Costs

variable {quiet : Prop} {α β : Type} {layers paid : Nat} {kept : α → Nat}

theorem more {paid' : Nat} {kept' : α → Nat} {part : Run α} (h : Costs quiet layers paid kept part)
    (le : ∀ a, paid + kept' a ≤ paid' + kept a) (enough : paid ≤ paid') :
    Costs quiet layers paid' kept' part := by
  intro shown answer shown' path ran
  obtain ⟨path, spent⟩ := h _ _ _ path ran
  refine ⟨path, spent.more ?_⟩
  cases answer with
  | ok a => exact le a
  | error _ => exact Nat.add_le_add_right enough 0

theorem bind {part : Run α} {next : α → Run β} {left : β → Nat} {total : Nat} {spare : α → Nat}
    (first : Costs quiet layers paid kept part) (rest : ∀ a, Costs quiet layers (spare a) left (next a))
    (le : ∀ a, paid + spare a ≤ total + kept a := by intros; (try dsimp only); omega)
    (enough : paid ≤ total := by omega) : Costs quiet layers total left (part >>= next) := by
  intro shown answer shown' path ran
  obtain ⟨⟨middle, between⟩, one, two⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨path, spent⟩ := first _ _ _ path one
  cases middle with
  | ok a =>
    obtain ⟨path, spent'⟩ := rest _ _ _ _ path two
    exact ⟨path, (spent.more (le a)).trans spent'⟩
  | error halt =>
    cases two
    exact ⟨path, spent.more (Nat.add_le_add_right enough 0)⟩

/-- After a part that neither hashes a path nor gives one. -/
theorem next {part : Run α} {next : α → Run β} {left : β → Nat} {spare : Nat}
    (first : Costs quiet layers 0 (fun _ => 0) part) (rest : ∀ a, Costs quiet layers spare left (next a)) :
    Costs quiet layers spare left (part >>= next) :=
  bind (spare := fun _ => spare) first rest (fun _ => Nat.le_of_eq (Nat.add_comm _ _))
    (Nat.zero_le _)

/-- What is left over may be dropped. -/
theorem free {part : Run α} (h : Costs quiet layers 0 (fun _ => 0) part) :
    Costs quiet layers paid (fun _ => 0) part := h.more (fun _ => by omega) (Nat.zero_le _)

theorem of_same {part : Run α} (same : ∀ shown answer shown', part.run.run shown =
    some (answer, shown') → shown'.modulePath = shown.modulePath ∧ shown'.proof = shown.proof) :
    Costs quiet layers 0 (fun _ => 0) part := by
  intro shown answer shown' path ran
  obtain ⟨one, two⟩ := same _ _ _ ran
  rw [one, two]
  refine ⟨path, ?_⟩
  cases answer <;> exact .same 0 _

theorem pure {a : α} : Costs quiet layers 0 (fun _ => 0) (pure a) := .of_same <| by
  rintro _ _ _ ⟨⟩
  exact ⟨rfl, rfl⟩

theorem throw {halt : Halt} : Costs quiet layers 0 (fun _ => 0) (throw halt : Run α) := .of_same <| by
  rintro _ _ _ ⟨⟩
  exact ⟨rfl, rfl⟩

theorem trap : Costs quiet layers 0 (fun _ => 0) (trap : Run α) := throw

theorem refuse : Costs quiet layers 0 (fun _ => 0) (refuse : Run α) := .of_same <| by rintro _ _ _ ⟨⟩

theorem get : Costs quiet layers 0 (fun _ => 0) (get : Run Shown) := .of_same <| by
  rintro _ _ _ ⟨⟩
  exact ⟨rfl, rfl⟩

theorem modifyView {change : View → View} : Costs quiet layers 0 (fun _ => 0) (modifyView change) :=
  .of_same <| by
    rintro _ _ _ ⟨⟩
    exact ⟨rfl, rfl⟩

theorem ite {holds : Prop} [Decidable holds] {one two : Run α} (h : Costs quiet layers paid kept one)
    (h' : Costs quiet layers paid kept two) : Costs quiet layers paid kept (if holds then one else two) := by
  split
  · exact h
  · exact h'

theorem require {holds : Prop} [Decidable holds] : Costs quiet layers 0 (fun _ => 0) (require holds) :=
  ite pure refuse

theorem orRefuse {x : Option α} : Costs quiet layers 0 (fun _ => 0) (orRefuse x) := by
  cases x with
  | none => exact refuse
  | some _ => exact pure

theorem read {part : Reading α} (h : Reading.Costs quiet paid kept part) :
    Costs quiet layers paid kept (read part) := by
  intro shown answer shown' path ran
  change (Check.orRefuse (part shown.proof) >>= fun r => _).run.run shown = _ at ran
  cases found : part shown.proof with
  | none =>
    rw [found] at ran
    cases ran
  | some r =>
    rw [found] at ran
    cases ran
    exact ⟨path, h _ _ _ found⟩

theorem push {value : RawValue} : Costs quiet layers 0 (fun _ => 0) (push value) := modifyView

theorem goTo {pc : ProgramCounter} : Costs quiet layers 0 (fun _ => 0) (goTo pc) := modifyView

theorem pop : Costs quiet layers 0 (fun _ => 0) pop := by
  refine get.next fun shown => ?_
  dsimp only
  split
  · exact refuse
  · exact modifyView.next fun _ => pure

theorem popInteger {width : Width} : Costs quiet layers 0 (fun _ => 0) (popInteger width) :=
  pop.next fun _ => orRefuse

theorem pushInteger {width : Width} {x : BitVec width.bits} :
    Costs quiet layers 0 (fun _ => 0) (pushInteger width x) := by
  cases width <;> exact push

theorem frame : Costs quiet layers 0 (fun _ => 0) frame := get.next fun _ => orRefuse

theorem module : Costs quiet layers 0 (fun _ => 0) module := get.next fun _ => pure

theorem near {argument : Hash32} : Costs quiet layers 0 (fun _ => 0) (near argument) :=
  require.next fun _ => pure

theorem addIndex {a b : Index} : Costs quiet layers 0 (fun _ => 0) (addIndex a b) :=
  require.next fun _ => pure

theorem pushCall {caller internals : Index} :
    Costs quiet layers 0 (fun _ => 0) (pushCall caller internals) :=
  get.next fun _ => push.next fun _ => push.next fun _ => push

theorem callForCaller {module function : Index} :
    Costs quiet layers 0 (fun _ => 0) (callForCaller module function) :=
  frame.next fun _ => pushCall.next fun _ => goTo

theorem goToValue {value : RawValue} : Costs quiet layers 0 (fun _ => 0) (goToValue value) :=
  ite goTo trap

/-- The path of the module is hashed for the second time. -/
theorem setModule {changed : ModuleView} :
    Costs quiet layers (16 * layers) (fun _ => 0) (setModule changed) := by
  intro shown answer shown' path ran
  change (Check.orRefuse (fold "Module merkle tree:" shown.view.pc.module.toNat
    changed.commitment shown.modulePath) >>= fun root => _).run.run shown = _ at ran
  cases h : fold "Module merkle tree:" shown.view.pc.module.toNat changed.commitment
      shown.modulePath with
  | none =>
    rw [h] at ran
    cases ran
  | some _ =>
    rw [h] at ran
    cases ran
    exact ⟨path, by dsimp only [keptAfter]; omega, Nat.le_refl _, rfl, fun _ => rfl⟩

theorem requireLeaf {address : Nat} : Costs quiet layers 0 (fun _ => 0) (requireLeaf address) :=
  module.next fun _ => ite trap pure

theorem readLeaf {address : Nat} :
    Costs quiet layers 0 (fun r => 16 * r.2.length) (readLeaf address) :=
  requireLeaf.next fun _ => module.next fun _ => read .leaf

theorem writeLeaf {address : Nat} {content : Bytes} {path : List Hash32} :
    Costs quiet layers (16 * path.length + 16 * layers) (fun _ => 0) (writeLeaf address content path) :=
  (read .putLeaf).bind (spare := fun _ => 16 * layers) fun _ => module.next fun _ => setModule

theorem deliver {address : Nat} {content piece : Bytes} {path : List Hash32} :
    Costs quiet layers (16 * path.length + 16 * layers) (fun _ => 0)
      (deliver address content piece path) :=
  writeLeaf.bind (spare := fun _ => 0) fun _ => push

theorem readLeaf' {address : Nat} : Costs quiet layers 0 (fun _ => 0) (Check.readLeaf address) :=
  readLeaf.more (fun _ => Nat.zero_le _) (Nat.le_refl _)

theorem variableAt' {root : Hash32} {index : Nat} :
    Costs quiet layers 0 (fun _ => 0) (Check.read (Reading.variable root index)) :=
  (read .variableAt).more (fun _ => Nat.zero_le _) (Nat.le_refl _)

theorem moduleAt {tag : String} {index : Nat} {root : Hash32} :
    Costs quiet layers 0 (fun _ => 0) (Check.read do
      let target ← Reading.module
      let _ ← openLeaf tag index target.commitment root
      return target) :=
  read (Reading.Costs.module.next fun _ => Reading.Costs.openLeaf'.next fun _ =>
    .pure (Nat.le_refl _))

/-- One part of an instruction that hashes no path itself. -/
macro "part_costs" : tactic => `(tactic| first
  | with_reducible exact Run.Costs.pure
  | with_reducible exact Run.Costs.throw
  | with_reducible exact Run.Costs.trap
  | with_reducible exact Run.Costs.refuse
  | with_reducible exact Run.Costs.get
  | with_reducible exact Run.Costs.require
  | with_reducible exact Run.Costs.orRefuse
  | with_reducible exact Run.Costs.modifyView
  | with_reducible exact Run.Costs.push
  | with_reducible exact Run.Costs.goTo
  | with_reducible exact Run.Costs.pop
  | with_reducible exact Run.Costs.popInteger
  | with_reducible exact Run.Costs.pushInteger
  | with_reducible exact Run.Costs.frame
  | with_reducible exact Run.Costs.module
  | with_reducible exact Run.Costs.near
  | with_reducible exact Run.Costs.addIndex
  | with_reducible exact Run.Costs.pushCall
  | with_reducible exact Run.Costs.callForCaller
  | with_reducible exact Run.Costs.goToValue
  | with_reducible exact Run.Costs.read Reading.Costs.memory
  | with_reducible exact Run.Costs.read Reading.Costs.write
  | with_reducible exact Run.Costs.read Reading.Costs.globalState
  | with_reducible exact Run.Costs.read Reading.Costs.popOther
  | with_reducible exact Run.Costs.read Reading.Costs.table
  | with_reducible exact Run.Costs.read Reading.Costs.element
  | with_reducible exact Run.Costs.moduleAt
  | with_reducible exact Run.Costs.variableAt'
  | with_reducible exact Run.Costs.readLeaf')

/-- Go through an instruction that hashes no path itself. -/
macro "run_costs" : tactic => `(tactic| repeat' first
  | with_reducible refine Run.Costs.next ?_ fun _ => ?_
  | with_reducible exact Run.Costs.setModule
  | part_costs
  | (with_reducible refine Run.Costs.free ?_; part_costs)
  | with_reducible apply Run.Costs.ite
  | split)

theorem indirect {argument : Hash32} : Costs quiet layers 0 (fun _ => 0) (indirect argument) := by
  unfold Check.indirect
  run_costs

/-- Every instruction. -/
theorem run {context : Context} {argument : Hash32} (known : Operation)
    (still : quiet → known ≠ .read_inbox_message) :
    Costs quiet layers (16 * layers) (fun _ => 0) (known.run context argument) := by
  cases known
  case call_indirect => exact indirect.next fun _ => get.next fun _ => callForCaller.free
  case memory_grow =>
    exact popInteger.next fun _ => module.next fun _ => ite
      (setModule.bind (spare := fun _ => 0) fun _ => push) push.free
  case local_set =>
    exact pop.next fun _ => frame.next fun _ =>
      (read .variableAt).bind (spare := fun r => 16 * r.2.length) fun _ => orRefuse.next fun _ =>
        (read .folded).bind (spare := fun _ => 0) fun _ => modifyView
  case global_set =>
    exact pop.next fun _ => module.next fun _ =>
      (read .variableAt).bind (spare := fun r => 16 * r.2.length + 16 * layers) fun _ =>
        orRefuse.next fun _ => (read .folded).bind (spare := fun _ => 16 * layers) fun _ => setModule
  case get_global_state_bytes32 =>
    exact get.next fun _ => (read .globalState).next fun _ => popInteger.next fun _ =>
      popInteger.next fun _ => ite
        (trap.next fun _ => readLeaf.bind (total := 16 * layers)
          (spare := fun r => 16 * r.2.length + 16 * layers) fun _ => writeLeaf)
        (readLeaf.bind (total := 16 * layers)
          (spare := fun r => 16 * r.2.length + 16 * layers) fun _ => writeLeaf)
  case read_preimage =>
    refine popInteger.next fun _ => popInteger.next fun _ => ?_
    split
    · exact trap.next fun _ => readLeaf.bind (total := 16 * layers) (spare := fun r => 16 * r.2.length + 16 * layers)
        fun _ => (read (Reading.Costs.number.next fun _ => Reading.Costs.require.next fun _ =>
          .preimage)).next fun _ => deliver
    · exact readLeaf.bind (total := 16 * layers) (spare := fun r => 16 * r.2.length + 16 * layers)
        fun _ => (read (Reading.Costs.number.next fun _ => Reading.Costs.require.next fun _ =>
          .preimage)).next fun _ => deliver
  case read_inbox_message =>
    refine popInteger.next fun _ => popInteger.next fun _ => popInteger.next fun _ =>
      ite (trap.next fun _ => ?_) ?_
    all_goals
      refine readLeaf.bind (total := 16 * layers) (spare := fun r => 16 * r.2.length + 16 * layers)
        fun _ => (read (Reading.Costs.number.next fun _ => .require)).next fun _ => ?_
      split
      · exact pure.next fun _ => (read (.message fun mine => still mine rfl)).next fun _ => deliver
      · exact pure.next fun _ => (read (.message fun mine => still mine rfl)).next fun _ => deliver
      · exact trap.next fun _ => (read (.message fun mine => still mine rfl)).next fun _ => deliver
  case link_module =>
    refine popInteger.next fun _ =>
      (readLeaf.more (kept' := fun _ => 0) (fun _ => Nat.zero_le _) (Nat.le_refl _)).next fun _ =>
        get.next fun _ => (read .last).bind (total := 16 * layers) (spare := fun r => 16 * r.2.1.length +
          16 * (r.2.2.getD []).length) fun r => ?_
    obtain ⟨last, path, after⟩ := r
    have done : ∀ {modules : Hash32}, Costs quiet layers 0 (fun _ => 0) (do
        let modules ← Pure.pure modules
        Check.modifyView fun view => { view with modules }
        Check.push (if last + 1 = 2 ^ 32 then ⟨0, context.full⟩
          else raw (.i32 (.ofNat 32 (last + 1))))) := pure.next fun _ => modifyView.next fun _ => push
    cases after with
    | none =>
      exact (read .folded).bind (total := 16 * path.length + 16 * ([] : List Hash32).length)
        (spare := fun _ => 0) fun _ => done
    | some shown =>
      exact orRefuse.next fun _ => (read .folded).bind
        (total := 16 * path.length + 16 * shown.length) (spare := fun _ => 0) fun _ => done
  case unlink_module =>
    exact get.next fun _ => (read .last).bind (total := 16 * layers)
      (spare := fun r => 16 * r.2.1.length) fun r => ite (orRefuse.next fun _ => modifyView.free)
        (orRefuse.next fun _ => (read (.folded (layers := r.2.1.length))).bind (total := 16 * r.2.1.length)
          (spare := fun _ => 0) fun _ => pure.next fun _ => modifyView)
  all_goals
    unfold Operation.run
    unfold Operation.run.setGlobalState
    run_costs

end Run.Costs

end Blanc.Nitro.Check
