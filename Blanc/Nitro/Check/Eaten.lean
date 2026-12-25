import Blanc.Nitro.Check.Inbox
import Blanc.Nitro.Check.Preimage
import Blanc.Nitro.Check.Short

/-!
# How much the two reads from outside eat

A preimage or a message is read to the end of the proof, whatever its length, and this is not
counted (`Reading.remaining`). What an honest proof shows in front of it is short: a word of memory
with its path, and one byte.
-/

namespace Blanc.Nitro.Check

open Jaune

/-! ## Parts that eat little -/

/-- A part of an instruction that eats at most this many bytes, whatever it gives. -/
def Run.Brief {α : Type} (size : Nat) (part : Run α) : Prop :=
  ∀ shown answer shown', part.run.run shown = some (answer, shown') →
    shown'.proof.taken ≤ shown.proof.taken + size

/-- A part of an instruction that eats nothing if the instruction stops there. -/
def Run.Early {α : Type} (part : Run α) : Prop :=
  ∀ shown halt shown', part.run.run shown = some (.error halt, shown') →
    shown'.proof.taken ≤ shown.proof.taken

/-- A read that goes to the end of the proof, which is not counted. -/
def Reading.Whole {α : Type} (part : Reading α) : Prop :=
  ∀ proof value proof', part proof = some (value, proof') →
    proof'.taken + proof'.rest.length ≤ proof.taken

theorem Reading.Whole.remaining {α : Type} {kept : α → Nat} {next : Bytes → Reading α}
    (rest : ∀ bytes, Reading.Costs False 0 kept (next bytes)) :
    Whole (Reading.remaining >>= next) := by
  intro proof value proof' ran
  exact (rest _ _ _ _ ran).rest

theorem Reading.Whole.preimage {kind offset : Nat} {hash : Bytes} :
    Whole (Reading.preimage kind offset hash) := by
  unfold Reading.preimage
  refine .remaining (kept := fun _ => 0) fun bytes => ?_
  have note : ∀ change : Proof → Proof, (∀ proof : Proof, (change proof).taken = proof.taken ∧
      (change proof).rest = proof.rest ∧ (change proof).folds = proof.folds ∧
        (change proof).values = proof.values) →
      Reading.Costs False 0 (fun _ => 0) (modify change : Reading PUnit) := by
    rintro change same proof _ _ ⟨⟩
    obtain ⟨one, two, three, four⟩ := same proof
    exact ⟨by rw [one, three]; exact Nat.le_refl _, by rw [one, two], four, fun no => no.elim⟩
  split
  · exact Reading.Costs.compare.next fun _ => Reading.Costs.require.next fun _ =>
      .pure (Nat.le_refl _)
  · refine Reading.Costs.require.next fun _ => Reading.Costs.next ?_ fun _ =>
      Reading.Costs.require.next fun _ => .pure (Nat.le_refl _)
    exact note _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
  · refine Reading.Costs.require.next fun _ => Reading.Costs.require.next fun _ =>
      Reading.Costs.next ?_ fun _ => .ite (.pure (Nat.le_refl _)) ?_
    · exact note _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
    exact Reading.Costs.require.next fun _ => .pure (Nat.le_refl _)
  · exact .refuse

theorem Reading.Whole.message {setting : Setting} {inbox : Inbox} {index offset : Nat} :
    Whole (Reading.message setting inbox index offset) := by
  unfold Reading.message
  refine .remaining (kept := fun _ => 0) fun bytes => ?_
  refine Reading.Costs.require.next fun _ => Reading.Costs.compare.next fun _ =>
    Reading.Costs.next ?_ fun _ => .pure (Nat.le_refl _)
  rintro proof _ _ ⟨⟩
  exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, fun no => no.elim⟩

namespace Run

variable {α β : Type}

theorem Brief.bind {size size' : Nat} {part : Run α} {next : α → Run β} (first : Brief size part)
    (rest : ∀ value, Brief size' (next value)) : Brief (size + size') (part >>= next) := by
  intro shown answer shown' ran
  rw [run_bind_eq] at ran
  obtain ⟨⟨middle, between⟩, one, two⟩ := Option.bind_eq_some_iff.mp ran
  have here := first _ _ _ one
  cases middle with
  | error _ =>
    cases two
    omega
  | ok value =>
    have := rest value _ _ _ two
    omega

theorem Early.bind {part : Run α} {next : α → Run β} (first : Brief 0 part)
    (rest : ∀ value, Early (next value)) : Early (part >>= next) := by
  intro shown halt shown' ran
  rw [run_bind_eq] at ran
  obtain ⟨⟨middle, between⟩, one, two⟩ := Option.bind_eq_some_iff.mp ran
  have here := first _ _ _ one
  cases middle with
  | error _ =>
    cases two
    exact here
  | ok value => exact (rest value _ _ _ two).trans here

theorem Brief.early {part : Run α} (h : Brief 0 part) : Early part := fun _ _ _ ran => h _ _ _ ran

theorem read_run (part : Reading α) (shown : Shown) :
    (read part).run.run shown = (part shown.proof).map fun r =>
      (.ok r.1, { shown with proof := r.2 }) := by
  change (Check.orRefuse (part shown.proof) >>= fun r => _).run.run shown = _
  cases part shown.proof <;> rfl

theorem Early.read {part : Reading α} : Early (read part) := by
  intro shown halt shown' ran
  rw [read_run] at ran
  cases h : part shown.proof <;> rw [h] at ran <;> cases ran

/-- After a read to the end of the proof there is nothing to count. -/
theorem Brief.whole {part : Reading α} {next : α → Run β} (first : Reading.Whole part)
    (rest : ∀ value layers, ∃ paid, Costs False layers paid (fun _ => 0) (next value)) :
    Brief 0 (read part >>= next) := by
  intro shown answer shown' ran
  rw [run_bind_eq, read_run] at ran
  cases h : part shown.proof with
  | none =>
    rw [h] at ran
    cases ran
  | some r =>
    rw [h] at ran
    have here := first _ _ _ h
    obtain ⟨paid, costs⟩ := rest r.1 _
    have := (costs _ _ _ rfl ran).2.rest
    dsimp only at this
    omega

theorem brief_get : Brief 0 (get : Run Shown) := by rintro _ _ _ ⟨⟩; exact Nat.le_refl _
theorem brief_pure {value : α} : Brief 0 (pure value) := by rintro _ _ _ ⟨⟩; exact Nat.le_refl _
theorem brief_trap : Brief 0 (trap : Run α) := by rintro _ _ _ ⟨⟩; exact Nat.le_refl _

theorem brief_orRefuse {x : Option α} : Brief 0 (orRefuse x) := by
  cases x with
  | none => rintro _ _ _ ⟨⟩
  | some _ => exact brief_pure

theorem brief_pop : Brief 0 pop := by
  refine brief_get.bind (size' := 0) fun shown => ?_
  dsimp only
  split
  · rintro _ _ _ ⟨⟩
  · rintro _ _ _ ⟨⟩
    exact Nat.le_refl _

theorem brief_popInteger {width : Width} : Brief 0 (popInteger width) :=
  brief_pop.bind (size' := 0) fun _ => brief_orRefuse

theorem brief_module : Brief 0 module := brief_get.bind (size' := 0) fun _ => brief_pure

theorem early_readLeaf {address : Nat} : Early (readLeaf address) := by
  refine .bind ?_ fun _ => .bind brief_module fun _ => .read
  refine brief_module.bind (size' := 0) fun _ => ?_
  split
  · exact brief_trap
  · exact brief_pure

theorem early_ite {holds : Prop} [Decidable holds] {one two : Run α} (h : Early one)
    (h' : Early two) : Early (if holds then one else two) := by
  split
  · exact h
  · exact h'

/-- What is done with the word that was read does not stop. -/
theorem Early.bind_pure {part : Run α} {next : α → β} (h : Early part) :
    Early (part >>= fun value => pure (next value)) := by
  intro shown halt shown' ran
  rw [run_bind_eq] at ran
  obtain ⟨⟨middle, between⟩, one, two⟩ := Option.bind_eq_some_iff.mp ran
  cases middle with
  | error _ =>
    cases two
    exact h _ _ _ one
  | ok value => cases two

theorem brief_zero : Brief 1 (read do Reading.require ((← .number 1) = 0)) := by
  intro shown answer shown' ran
  rw [read_run] at ran
  obtain ⟨⟨value, proof⟩, one, two⟩ := Option.map_eq_some_iff.mp ran
  cases two
  obtain ⟨⟨byte, proof1⟩, one, two⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨⟨bytes, proof2⟩, one, three⟩ := Option.bind_eq_some_iff.mp one
  cases three
  cases require_eq two
  unfold Reading.take at one
  split at one <;> cases one
  exact Nat.le_refl _

theorem brief_deliver {part : Reading Bytes} (whole : Reading.Whole part) {address : Nat}
    {content : Bytes} {path : List Hash32} :
    Brief 0 (read part >>= fun piece => deliver address content piece path) :=
  .whole whole fun _ _ => ⟨_, Costs.deliver⟩

/-- The byte and the rest of the proof, in one read. -/
theorem brief_byte {part : Reading Bytes} (whole : Reading.Whole part) {address : Nat}
    {content : Bytes} {path : List Hash32} :
    Brief 1 (read (do Reading.require ((← .number 1) = 0); part) >>= fun piece =>
      deliver address content piece path) := by
  intro shown answer shown' ran
  have same : (read (do Reading.require ((← .number 1) = 0); part) >>= fun piece =>
      deliver address content piece path).run.run shown =
        (read (do Reading.require ((← .number 1) = 0)) >>= fun _ => read part >>= fun piece =>
          deliver address content piece path).run.run shown := by
    rw [run_bind_eq, run_bind_eq, read_run, read_run]
    change Option.bind (Option.map _ ((Reading.number 1 shown.proof).bind fun r =>
      (Reading.require (r.1 = 0) r.2).bind fun r => part r.2)) _ =
        Option.bind (Option.map _ ((Reading.number 1 shown.proof).bind fun r =>
          Reading.require (r.1 = 0) r.2)) _
    cases Reading.number 1 shown.proof with
    | none => rfl
    | some r =>
      dsimp only [Option.bind]
      cases Reading.require (r.1 = 0) r.2 with
      | none => rfl
      | some r =>
        dsimp only [Option.map]
        rw [run_bind_eq, read_run]
        cases part r.2 <;> rfl
  rw [same] at ran
  exact brief_zero.bind (size' := 0) (fun _ => brief_deliver whole) _ _ _ ran

end Run

/-! ## The two instructions -/

variable {mode : Mode} {context : Context} {supply : Supply} {blobProof : Bytes} {state : Running}
  {module : Module}

/-- An instruction that reads a word of memory, one byte, and then the rest of the proof. -/
theorem little_of_front {α β : Type} {known : Operation} {argument : Hash32} {front : Run α}
    {back : α → Run Unit} {rule : Execution β} {good : α → β → Shown → Running → Prop}
    {left word : Bytes} (mine : mode.honest)
    (short : word.length ≤ 897)
    (parts : known.run context argument = front >>= back) (early : Run.Early front)
    {kept : α → Nat} (costs : ∀ layers, Run.Costs False layers 0 kept front)
    (follows : Follows mode (Popped mode state (word ++ left) 0) front rule good)
    (ends : ∀ a b shown now, good a b shown now → shown.proof.rest = left)
    (brief : ∀ a, Run.Brief 1 (back a))
    (defined : (rule.run.run state).isSome) {shown shown' : Shown} {answer : Except Halt Unit}
    (start : Popped mode state (word ++ left) 0 shown state)
    (ran : (known.run context argument).run.run shown = some (answer, shown')) :
    shown'.proof.taken ≤ shown.proof.taken + 3131 := by
  rw [parts, run_bind_eq] at ran
  obtain ⟨⟨middle, between⟩, one, two⟩ := Option.bind_eq_some_iff.mp ran
  cases middle with
  | error _ =>
    cases two
    exact (early _ _ _ one).trans (Nat.le_add_right _ _)
  | ok a =>
    obtain ⟨⟨result, after⟩, defined⟩ := Option.isSome_iff_exists.mp defined
    have h := follows shown state start result after defined
    rw [one] at h
    have h := h fun no => absurd mine no
    cases result with
    | error _ => exact h.elim
    | ok b =>
      have rest := ends _ _ _ _ h
      have eaten := (costs _ _ _ _ rfl one).2.rest
      have := brief a _ _ _ two
      rw [rest, start.extra mine, List.length_append] at eaten
      omega

theorem little_message (mine : mode.honest) (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) {inbox : Inbox}
    (defined : (((Instruction.read_inbox_message inbox).execute context.setting supply).run.run
      state).isSome) {shown shown' : Shown} {answer : Except Halt Unit}
    (start : Popped mode state
      ((Instruction.read_inbox_message inbox).shown state module supply blobProof).bytes 0 shown state)
    (ran : (Operation.read_inbox_message.run context
      (Instruction.read_inbox_message inbox).argument.digest).run.run shown = some (answer, shown')) :
    shown'.proof.taken ≤ shown.proof.taken + 3131 := by
  have argument : (Instruction.read_inbox_message inbox).argument.digest.toNat = inbox.number :=
    number_digest (by cases inbox <;> decide)
  have extra : ((Instruction.read_inbox_message inbox).shown state module supply blobProof).bytes =
      (module.memory.shownWord (integerAt state.active.values 1)).bytes ++ ((number 1 0).bytes ++
        (match (generalizing := false) supply with
          | .message _ _ content => Commitment.raw content
          | _ => .raw []).bytes) := by
    unfold Instruction.shown
    dsimp only
    rw [Commitment.bytes_append, Commitment.bytes_append, List.append_assoc]
    cases supply <;> rfl
  rw [extra] at start
  generalize (Instruction.read_inbox_message inbox).argument.digest = digest at argument ran
  have parts := message_run (context := context) digest
  rw [argument] at parts
  refine little_of_front (kept := fun _ => 0) mine (module.memory.size_shownWord _) parts ?_
    (fun _ => ?_) (follows_messageFront standing here)
    (fun _ _ _ _ h => h.2.2.extra mine) (fun a => ?_) ?_ start ran
  · unfold messageFront
    refine .bind Run.brief_popInteger fun _ => .bind Run.brief_popInteger fun _ =>
      .bind Run.brief_popInteger fun _ => ?_
    refine Run.early_ite (.bind Run.brief_trap fun _ => ?_) ?_
    all_goals exact Run.early_readLeaf.bind_pure
  · unfold messageFront
    refine .next .popInteger fun _ => .next .popInteger fun _ => .next .popInteger fun _ => ?_
    refine .ite (.next .trap fun _ => ?_) ?_
    all_goals exact Run.Costs.readLeaf'.next fun _ => .pure
  · unfold messageBack
    refine Run.brief_zero.bind (size' := 0) fun _ => ?_
    split
    · exact (Run.brief_pure.bind (size' := 0)) fun _ => Run.brief_deliver .message
    · exact (Run.brief_pure.bind (size' := 0)) fun _ => Run.brief_deliver .message
    · exact (Run.brief_trap.bind (size' := 0)) fun _ => Run.brief_deliver .message
  · rw [message_rule, rule_bind_eq] at defined
    cases h : (messageFrontRule context.setting.maxInboxMessagesRead inbox).run.run state with
    | none =>
      rw [h] at defined
      cases defined
    | some _ => rfl

theorem little_preimage (mine : mode.honest) (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) {kind : PreimageKind}
    (defined : (((Instruction.read_preimage kind).execute context.setting supply).run.run
      state).isSome) {shown shown' : Shown} {answer : Except Halt Unit}
    (start : Popped mode state
      ((Instruction.read_preimage kind).shown state module supply blobProof).bytes 0 shown state)
    (ran : (Operation.read_preimage.run context
      (Instruction.read_preimage kind).argument.digest).run.run shown = some (answer, shown')) :
    shown'.proof.taken ≤ shown.proof.taken + 3131 := by
  have extra : (Instruction.shown state module supply blobProof (.read_preimage kind)).bytes =
      (module.memory.shownWord (integerAt state.active.values 1)).bytes ++
        ((Nitro.number 1 0).bytes ++ (match kind, supply with
          | .versionedHash, _ => Commitment.raw blobProof
          | _, .preimage content => .raw content
          | _, _ => .raw []).bytes) := by
    unfold Instruction.shown
    dsimp only
    rw [Commitment.bytes_append, Commitment.bytes_append, List.append_assoc]
    cases kind <;> cases supply <;> rfl
  rw [extra] at start
  refine little_of_front (kept := fun _ => 0) mine (module.memory.size_shownWord _)
    (preimage_run _) ?_ (fun _ => ?_) (follows_preimageFront standing here)
    (fun _ _ _ _ h => h.2.2.2.extra mine) (fun a => ?_) ?_ start ran
  · unfold preimageFront
    refine .bind Run.brief_popInteger fun _ => .bind Run.brief_popInteger fun _ => ?_
    refine Run.early_ite (.bind Run.brief_trap fun _ => ?_) ?_
    all_goals exact Run.early_readLeaf.bind_pure
  · unfold preimageFront
    refine .next .popInteger fun _ => .next .popInteger fun _ => ?_
    refine .ite (.next .trap fun _ => ?_) ?_
    all_goals exact Run.Costs.readLeaf'.next fun _ => .pure
  · exact Run.brief_byte .preimage
  · rw [preimage_rule, rule_bind_eq] at defined
    cases h : preimageFrontRule.run.run state with
    | none =>
      rw [h] at defined
      cases defined
    | some _ => rfl

end Blanc.Nitro.Check
