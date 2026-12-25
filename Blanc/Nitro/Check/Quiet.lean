import Blanc.Nitro.Check.Execute

/-!
# What asks the Bridge nothing

Only `Reading.message` notes accumulators that a program asks the Bridge for. A part of the programs
is `Quiet` if it leaves these notes as they were.
-/

namespace Blanc.Nitro.Check

open Jaune

/-- A read that asks the Bridge nothing. -/
def Reading.Quiet {α : Type} (part : Reading α) : Prop :=
  ∀ proof value proof', part proof = some (value, proof') → proof'.questions = proof.questions

/-- A part of an instruction that asks the Bridge nothing. -/
def Run.Quiet {α : Type} (part : Run α) : Prop :=
  ∀ shown answer shown', part.run.run shown = some (answer, shown') →
    shown'.proof.questions = shown.proof.questions

namespace Reading.Quiet

variable {α β : Type}

theorem pure {value : α} : Quiet (pure value) := by
  rintro _ _ _ ⟨⟩
  rfl

theorem refuse : Quiet (refuse : Reading α) := by rintro _ _ _ ⟨⟩

theorem bind {part : Reading α} {next : α → Reading β} (first : Quiet part)
    (rest : ∀ value, Quiet (next value)) : Quiet (part >>= next) := by
  intro proof answer proof' ran
  obtain ⟨⟨value, between⟩, one, two⟩ := Option.bind_eq_some_iff.mp ran
  exact (rest _ _ _ _ two).trans (first _ _ _ one)

theorem ite {holds : Prop} [Decidable holds] {one two : Reading α} (h : Quiet one)
    (h' : Quiet two) : Quiet (if holds then one else two) := by
  split
  · exact h
  · exact h'

theorem require {holds : Prop} [Decidable holds] : Quiet (require holds) := ite pure refuse

theorem orRefuse {x : Option α} : Quiet (orRefuse x) := by
  cases x with
  | none => exact refuse
  | some _ => exact pure

/-- A note about something else. -/
theorem modify {change : Proof → Proof}
    (keeps : ∀ proof : Proof, (change proof).questions = proof.questions) :
    Quiet (modify change) := by
  rintro proof _ _ ⟨⟩
  exact keeps proof

theorem take {size : Nat} : Quiet (take size) := by
  intro proof value proof' ran
  unfold Reading.take at ran
  split at ran <;> cases ran
  rfl

theorem remaining : Quiet remaining := by
  rintro _ _ _ ⟨⟩
  rfl

theorem number {size : Nat} : Quiet (number size) := take.bind fun _ => pure
theorem word : Quiet word := take.bind fun _ => pure

theorem many {item : Reading α} (one : Quiet item) : ∀ count, Quiet (many item count)
  | 0 => pure
  | count + 1 => one.bind fun _ => (many one count).bind fun _ => pure

theorem note {shown : Commitment} : Quiet (note shown) := modify fun _ => rfl
theorem folded {layers : Nat} : Quiet (folded layers) := modify fun _ => rfl

theorem compare {shown : Commitment} {expected : Bytes} : Quiet (compare shown expected) :=
  require.bind fun _ => note

theorem path : Quiet path := number.bind fun count => many word count

theorem openLeaf {tag : String} {index : Nat} {leaf : Commitment} {root : Hash32} :
    Quiet (openLeaf tag index leaf root) :=
  path.bind fun _ => orRefuse.bind fun _ => folded.bind fun _ => compare.bind fun _ => pure

theorem leaf {root : Hash32} {position : Nat} : Quiet (leaf root position) :=
  take.bind fun _ => openLeaf.bind fun _ => pure

theorem putLeaf {position : Nat} {content : Bytes} {path : List Hash32} :
    Quiet (putLeaf position content path) :=
  orRefuse.bind fun _ => folded.bind fun _ => note.bind fun _ => pure

end Reading.Quiet

namespace Run.Quiet

variable {α β : Type}

theorem pure {value : α} : Quiet (pure value) := by
  rintro _ _ _ ⟨⟩
  rfl

theorem trap : Quiet (trap : Run α) := by
  rintro _ _ _ ⟨⟩
  rfl

theorem refuse : Quiet (refuse : Run α) := by rintro _ _ _ ⟨⟩

theorem get : Quiet (get : Run Shown) := by
  rintro _ _ _ ⟨⟩
  rfl

theorem bind {part : Run α} {next : α → Run β} (first : Quiet part)
    (rest : ∀ value, Quiet (next value)) : Quiet (part >>= next) := by
  intro shown answer shown' ran
  obtain ⟨⟨middle, between⟩, one, two⟩ := Option.bind_eq_some_iff.mp ran
  cases middle with
  | ok value => exact (rest _ _ _ _ two).trans (first _ _ _ one)
  | error halt =>
    cases two
    exact first _ _ _ one

theorem ite {holds : Prop} [Decidable holds] {one two : Run α} (h : Quiet one) (h' : Quiet two) :
    Quiet (if holds then one else two) := by
  split
  · exact h
  · exact h'

theorem require {holds : Prop} [Decidable holds] : Quiet (require holds) := ite pure refuse

theorem orRefuse {x : Option α} : Quiet (orRefuse x) := by
  cases x with
  | none => exact refuse
  | some _ => exact pure

theorem read {part : Reading α} (keeps : Reading.Quiet part) : Quiet (read part) := by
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

theorem modifyView {change : View → View} : Quiet (modifyView change) := by
  rintro _ _ _ ⟨⟩
  rfl

theorem push {value : RawValue} : Quiet (push value) := modifyView
theorem goTo {pc : ProgramCounter} : Quiet (goTo pc) := modifyView

theorem pop : Quiet pop := by
  refine get.bind fun shown => ?_
  dsimp only
  split
  · exact refuse
  · exact modifyView.bind fun _ => pure

theorem popInteger {width : Width} : Quiet (popInteger width) := pop.bind fun _ => orRefuse
theorem frame : Quiet frame := get.bind fun _ => orRefuse
theorem module : Quiet module := get.bind fun _ => pure

theorem setModule {changed : ModuleView} : Quiet (setModule changed) := by
  intro shown answer shown' ran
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
    rfl

theorem readLeaf {address : Nat} : Quiet (readLeaf address) :=
  Run.Quiet.bind (module.bind fun _ => ite trap pure) fun _ => module.bind fun _ => read .leaf

theorem writeLeaf {address : Nat} {content : Bytes} {path : List Hash32} :
    Quiet (writeLeaf address content path) :=
  (read .putLeaf).bind fun _ => module.bind fun _ => setModule

theorem deliver {address : Nat} {content piece : Bytes} {path : List Hash32} :
    Quiet (deliver address content piece path) := writeLeaf.bind fun _ => push

end Run.Quiet

end Blanc.Nitro.Check
