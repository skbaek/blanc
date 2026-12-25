import Blanc.Nitro.Check.Follow

/-!
# Every instruction only adds to the strings that were compared
-/

namespace Blanc.Nitro.Check

open Jaune

namespace Reading.Grows

variable {α : Type}

theorem ite {holds : Prop} [Decidable holds] {one two : Reading α} (h : Grows one)
    (h' : Grows two) : Grows (if holds then one else two) := by
  split
  · exact h
  · exact h'

/-- Go through a read part by part. -/
macro "reading_grows" : tactic => `(tactic| repeat' first
  | with_reducible exact Reading.Grows.pure
  | with_reducible exact Reading.Grows.refuse
  | with_reducible exact Reading.Grows.require
  | with_reducible exact Reading.Grows.orRefuse
  | with_reducible exact Reading.Grows.take
  | with_reducible exact Reading.Grows.remaining
  | with_reducible exact Reading.Grows.number
  | with_reducible exact Reading.Grows.word
  | with_reducible exact Reading.Grows.index
  | with_reducible exact Reading.Grows.note
  | with_reducible exact Reading.Grows.compare
  | with_reducible exact Reading.Grows.folded
  | with_reducible exact Reading.Grows.path
  | with_reducible exact Reading.Grows.openLeaf
  | with_reducible exact Reading.Grows.value
  | exact Reading.Grows.modify fun _ =>
      ⟨List.Subset.refl _, List.subset_cons_self _ _, List.Subset.refl _⟩
  | exact Reading.Grows.modify fun _ =>
      ⟨List.Subset.refl _, List.Subset.refl _, List.subset_cons_self _ _⟩
  | exact Reading.Grows.modify fun _ =>
      ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  | with_reducible apply Reading.Grows.ite
  | with_reducible refine Reading.Grows.bind ?_ fun _ => ?_
  | split)

theorem module : Grows module := by
  unfold Reading.module
  reading_grows

theorem globalState {hash : Hash32} : Grows (globalState hash) := by
  unfold Reading.globalState
  reading_grows

theorem instructions : Grows instructions := by
  unfold Reading.instructions
  exact number.bind fun count => many (by reading_grows) count

theorem leaf {root : Hash32} {position : Nat} : Grows (leaf root position) := by
  unfold Reading.leaf
  reading_grows

theorem putLeaf {position : Nat} {content : Bytes} {path : List Hash32} :
    Grows (putLeaf position content path) := by
  unfold Reading.putLeaf
  reading_grows

theorem memory {root : Hash32} {address size : Nat} : Grows (memory root address size) :=
  leaf.bind fun _ => ite pure (leaf.bind fun _ => pure)

theorem write {root : Hash32} {address : Nat} {bytes : Bytes} : Grows (write root address bytes) :=
  leaf.bind fun _ => putLeaf.bind fun _ => ite pure (leaf.bind fun _ => putLeaf)

theorem preimage {kind offset : Nat} {hash : Bytes} : Grows (preimage kind offset hash) := by
  unfold Reading.preimage
  reading_grows

theorem message {setting : Setting} {inbox : Inbox} {index offset : Nat} :
    Grows (message setting inbox index offset) := by
  unfold Reading.message
  reading_grows

theorem last {root : Hash32} : Grows (last root) := by
  unfold Reading.last
  exact module.bind fun _ => by reading_grows

theorem popOther {others : Others} : Grows (popOther others) := by
  unfold Reading.popOther
  reading_grows

theorem table {argument tables : Hash32} : Grows (table argument tables) := by
  unfold Reading.table
  reading_grows

theorem element {elements : Hash32} {index : Nat} : Grows (element elements index) := by
  unfold Reading.element
  reading_grows

end Reading.Grows

namespace Run.Grows

theorem near {argument : Hash32} : Grows (near argument) := require.bind fun _ => pure

theorem addIndex {a b : Index} : Grows (addIndex a b) := require.bind fun _ => pure

theorem pushCall {caller internals : Index} : Grows (pushCall caller internals) :=
  get.bind fun _ => push.bind fun _ => push.bind fun _ => push

theorem callForCaller {module function : Index} : Grows (callForCaller module function) :=
  frame.bind fun _ => pushCall.bind fun _ => goTo

theorem setModule {changed : ModuleView} : Grows (setModule changed) := by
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
    exact ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩

theorem goToValue {value : RawValue} : Grows (goToValue value) := ite goTo trap

theorem requireLeaf {address : Nat} : Grows (requireLeaf address) :=
  module.bind fun _ => ite trap pure

theorem readLeaf {address : Nat} : Grows (readLeaf address) :=
  requireLeaf.bind fun _ => module.bind fun _ => read .leaf

theorem writeLeaf {address : Nat} {content : Bytes} {path : List Hash32} :
    Grows (writeLeaf address content path) :=
  (read .putLeaf).bind fun _ => module.bind fun _ => setModule

theorem deliver {address : Nat} {content piece : Bytes} {path : List Hash32} :
    Grows (deliver address content piece path) := writeLeaf.bind fun _ => push

/-- Go through an instruction part by part. -/
macro "run_grows" : tactic => `(tactic| repeat' first
  | with_reducible exact Run.Grows.pure
  | with_reducible exact Run.Grows.throw
  | with_reducible exact Run.Grows.trap
  | with_reducible exact Run.Grows.refuse
  | with_reducible exact Run.Grows.get
  | with_reducible exact Run.Grows.require
  | with_reducible exact Run.Grows.orRefuse
  | with_reducible exact Run.Grows.modifyView
  | with_reducible exact Run.Grows.push
  | with_reducible exact Run.Grows.goTo
  | with_reducible exact Run.Grows.pop
  | with_reducible exact Run.Grows.popInteger
  | with_reducible exact Run.Grows.pushInteger
  | with_reducible exact Run.Grows.frame
  | with_reducible exact Run.Grows.module
  | with_reducible exact Run.Grows.near
  | with_reducible exact Run.Grows.addIndex
  | with_reducible exact Run.Grows.pushCall
  | with_reducible exact Run.Grows.callForCaller
  | with_reducible exact Run.Grows.setModule
  | with_reducible exact Run.Grows.goToValue
  | with_reducible exact Run.Grows.requireLeaf
  | with_reducible exact Run.Grows.readLeaf
  | with_reducible exact Run.Grows.writeLeaf
  | with_reducible exact Run.Grows.deliver
  | with_reducible exact Run.Grows.read Reading.Grows.variableAt
  | with_reducible exact Run.Grows.read Reading.Grows.folded
  | with_reducible exact Run.Grows.read Reading.Grows.memory
  | with_reducible exact Run.Grows.read Reading.Grows.write
  | with_reducible exact Run.Grows.read Reading.Grows.globalState
  | with_reducible exact Run.Grows.read Reading.Grows.last
  | with_reducible exact Run.Grows.read Reading.Grows.popOther
  | with_reducible exact Run.Grows.read Reading.Grows.table
  | with_reducible exact Run.Grows.read Reading.Grows.element
  | with_reducible exact Run.Grows.read Reading.Grows.message
  | with_reducible exact Run.Grows.read (Reading.Grows.number.bind fun _ => Reading.Grows.require)
  | with_reducible exact Run.Grows.read (Reading.Grows.number.bind fun _ => Reading.Grows.require.bind fun _ =>
      Reading.Grows.preimage)
  | with_reducible exact Run.Grows.read (Reading.Grows.module.bind fun _ => Reading.Grows.openLeaf.bind fun _ =>
      Reading.Grows.pure)
  | with_reducible apply Run.Grows.ite
  | with_reducible refine Run.Grows.bind ?_ fun _ => ?_
  | split)

theorem indirect {argument : Hash32} : Grows (indirect argument) := by
  unfold Check.indirect
  run_grows

theorem run {context : Context} {argument : Hash32} (known : Operation) :
    Grows (known.run context argument) := by
  cases known
  case call_indirect => exact indirect.bind fun _ => get.bind fun _ => callForCaller
  all_goals
    unfold Operation.run
    unfold Operation.run.setGlobalState
    run_grows

end Run.Grows

end Blanc.Nitro.Check
