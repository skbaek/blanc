import Blanc.Nitro.Check.Memory
import Blanc.Nitro.Check.Quiet
import Blanc.Nitro.Check.Rules

/-!
# Reading a message of an inbox

The Bridge's accumulator for a delayed message does not cover the 12 bytes in front of the sender's
address. So the programs may read a message that differs from the one that the rule is given, but
only there (`SameMessage`).
-/

namespace Blanc.Nitro.Check

open Jaune

/-! ## What an accumulator says of a message -/

/-- The same message, except for the 12 bytes in front of the sender's address if it is a delayed
one. -/
def SameMessage (other content : Bytes) : Inbox → Prop
  | .sequencer => other = content
  | .delayed => ∃ padding : Vector UInt8 12,
      other = content.take 1 ++ padding.toList ++ content.drop 13

/-- The supplies that the programs cannot tell from this one. -/
def SameSupply (supply other : Supply) : Prop :=
  match supply with
  | .message inbox index content =>
    ∃ bytes, other = .message inbox index bytes ∧ SameMessage bytes content inbox
  | _ => other = supply

theorem SameSupply.exists (supply : Supply) : ∃ other, SameSupply supply other := by
  cases supply with
  | message inbox index content =>
    cases inbox with
    | sequencer => exact ⟨_, _, rfl, rfl⟩
    | delayed => exact ⟨_, _, rfl, Vector.replicate 12 0, rfl⟩
  | _ => exact ⟨_, rfl⟩

theorem SameMessage.refl {content : Bytes} {inbox : Inbox}
    (long : inbox.headerSize ≤ content.length) : SameMessage content content inbox := by
  cases inbox with
  | sequencer => rfl
  | delayed =>
    have long : 113 ≤ content.length := long
    refine ⟨⟨((content.drop 1).take 12).toArray, ?_⟩, ?_⟩
    · rw [List.size_toArray, List.length_take, List.length_drop]
      omega
    · change content = content.take 1 ++ (content.drop 1).take 12 ++ content.drop 13
      rw [List.append_assoc, show content.drop 13 = (content.drop 1).drop 12 by rw [List.drop_drop],
        List.take_append_drop, List.take_append_drop]

theorem length_accumulatorAfter (setting : Setting) (inbox : Inbox) (count : Nat) :
    (setting.accumulatorAfter inbox count).bytes.length = 32 := by
  cases count with
  | zero => rfl
  | succ _ => exact length_word _

theorem sameMessage {strings : Bytes → Prop} (apart : NoCollision strings) {setting : Setting}
    {index : Nat} {other content : Bytes} {inbox : Inbox}
    (h : (setting.messageAccumulator index other inbox).Within strings)
    (h' : (setting.messageAccumulator index content inbox).Within strings)
    (long : inbox.headerSize ≤ other.length)
    (same : (setting.messageAccumulator index other inbox).bytes =
      (setting.messageAccumulator index content inbox).bytes) : SameMessage other content inbox := by
  cases inbox with
  | sequencer =>
    have middle := (append_split (append_split' (apart.open h h' same)
      ((length_accumulatorAfter _ _ _).trans (length_accumulatorAfter _ _ _).symm)).1 rfl).2
    exact apart.open (a := .raw other) (b := .raw content) h.content.left.right
      h'.content.left.right middle
  | delayed =>
    have long : 113 ≤ other.length := long
    have inner := (append_split (apart.open h h' same) rfl).2
    obtain ⟨front, data⟩ := append_split' (apart.open h.content.right h'.content.right inner)
      ((Commitment.length_keccak _).trans (Commitment.length_keccak _).symm)
    have data : other.drop 113 = content.drop 113 := apart.open (a := .raw _) (b := .raw _)
      h.content.right.content.right h'.content.right.content.right data
    have front : other.extract 0 1 ++ other.extract 13 113 =
      content.extract 0 1 ++ content.extract 13 113 := front
    rw [List.extract_eq_take_drop, List.extract_eq_take_drop, List.extract_eq_take_drop,
      List.extract_eq_take_drop, List.drop_zero, List.drop_zero] at front
    have lengths := congrArg List.length front
    simp only [List.length_append, List.length_take, List.length_drop] at lengths
    obtain ⟨first, rest⟩ := List.append_inj front (by
      rw [List.length_take, List.length_take]
      omega)
    have tail : other.drop 13 = content.drop 13 := by
      rw [← List.take_append_drop (113 - 13) (other.drop 13),
        ← List.take_append_drop (113 - 13) (content.drop 13), List.drop_drop, List.drop_drop, rest]
      exact congrArg _ data
    refine ⟨⟨((other.drop 1).take 12).toArray, ?_⟩, ?_⟩
    · rw [List.size_toArray, List.length_take, List.length_drop]
      omega
    · change other = content.take 1 ++ (other.drop 1).take 12 ++ content.drop 13
      rw [← tail, show content.take 1 = other.take 1 from first.symm, List.append_assoc,
        show other.drop 13 = (other.drop 1).drop 12 by rw [List.drop_drop],
        List.take_append_drop, List.take_append_drop]

/-! ## The bytes that are read -/

variable {mode : Mode} {context : Context} {supply : Supply} {blobProof : Bytes} {state : Running}
  {module : Module}

/-- What the programs have made sure of when they have read the bytes of a message. -/
structure ReadMessage (setting : Setting) (inbox : Inbox) (index : Nat) (content bytes : Bytes) :
    Prop where
  long : inbox.headerSize ≤ bytes.length
  recorded : (setting.messageAccumulator index bytes inbox).bytes =
    (setting.accumulator inbox index).toBytes
  same : SameMessage bytes content inbox

/-- The bytes that the programs read are those of a message with the same accumulator. -/
theorem gives_message {setting : Setting} {inbox : Inbox} {index offset : Nat} {content : Bytes}
    (long : inbox.headerSize ≤ content.length)
    (recorded : (setting.messageAccumulator index content inbox).bytes =
      (setting.accumulator inbox index).toBytes)
    (known : ¬ mode.honest → (setting.messageAccumulator index content inbox).Within mode.supplied)
    {proof : Proof} (honest : mode.honest → proof.rest = content) :
    Gives mode (fun piece proof' => piece = proof.rest.extract offset (offset + 32) ∧
      (mode.honest → proof'.rest = []) ∧ ReadMessage setting inbox index content proof.rest)
      (Reading.message setting inbox index offset proof) := by
  change Gives mode _ ((Reading.require (inbox.headerSize ≤ proof.rest.length) >>= fun _ =>
    Reading.compare (setting.messageAccumulator index proof.rest inbox)
      (setting.accumulator inbox index).toBytes >>= fun _ =>
        (modify fun proof' : Proof => { proof' with
          questions := questions inbox index proof.rest ++ proof'.questions } : Reading Unit) >>=
        fun _ => pure (proof.rest.extract offset (offset + 32))) { proof with rest := [] })
  refine Gives.ask (fun mine => ?_) fun fits => ?_
  · rw [honest mine]
    exact long
  refine Gives.bind (good := fun _ proof' => proof'.rest = [] ∧
    ReadMessage setting inbox index content proof.rest) ?_
      (fun _ _ h _ => ⟨rfl, fun _ => h.1, h.2⟩) fun _ => by reading_grows
  refine Gives.ask (fun mine => ?_) fun equal => ?_
  · rw [honest mine]
    exact recorded
  · refine fun fair => ⟨rfl, fits, equal, ?_⟩
    by_cases mine : mode.honest
    · rw [honest mine]
      exact .refl long
    · exact sameMessage (mode.binding mine)
        ((fair.within mine (List.subset_append_right _ _)).mono fun _ h => .inl h)
        ((known mine).mono fun _ h => .inr h) fits (equal.trans recorded.symm)

/-! ## The instruction in two parts

The first part does not depend on the message. When it is done, the bytes that are left of the
proof say which message the programs read.
-/

/-- The programs until they come to the message. -/
def messageFront (last : U256) (inbox : Nat) :
    Run (BitVec 32 × BitVec 32 × BitVec 64 × Bytes × List Hash32) := do
  let offset ← popInteger .w32
  let address ← popInteger .w32
  let index ← popInteger .w64
  if inbox = 0 ∧ last.toNat ≤ index.toNat then trap
  let (content, path) ← readLeaf address.toNat
  return (offset, address, index, content, path)

/-- The programs from the message on. -/
def messageBack (setting : Setting) (argument : Nat) (offset address : BitVec 32)
    (index : BitVec 64) (content : Bytes) (path : List Hash32) : Run Unit := do
  read do .require ((← .number 1) = 0)
  let inbox : Inbox ← match argument with
    | 0 => pure .sequencer
    | 1 => pure .delayed
    | _ => trap
  let piece ← read (.message setting inbox index.toNat offset.toNat)
  deliver address.toNat content piece path

/-- The rule until it comes to the message. -/
def messageFrontRule (last : U256) (inbox : Inbox) :
    Execution (BitVec 32 × BitVec 32 × BitVec 64 × Bytes) := do
  let offset ← Execution.popInteger .w32
  let address ← Execution.popInteger .w32
  let index ← Execution.popInteger .w64
  if inbox = .sequencer ∧ last.toNat ≤ index.toNat then Execution.fail
  let word ← Execution.orFail ((← Execution.module).memory.readWord address.toNat)
  return (offset, address, index, word)

/-- The rule from the message on. -/
def messageBackRule (setting : Setting) (supply : Supply) (inbox : Inbox)
    (offset address : BitVec 32) (index : BitVec 64) : Execution Unit := do
  match supply with
  | .message suppliedInbox suppliedIndex content =>
    if suppliedInbox ≠ inbox ∨ suppliedIndex ≠ index then Execution.invalid
    if content.length < inbox.headerSize then Execution.invalid
    let accumulator := setting.accumulator inbox index.toNat
    if (supply.commitment setting).bytes ≠ accumulator.toBytes then Execution.invalid
    Execution.deliver address.toNat (content.extract offset.toNat (offset.toNat + 32))
  | _ => Execution.invalid

theorem message_run (argument : Hash32) :
    Operation.run context argument .read_inbox_message =
      messageFront context.setting.maxInboxMessagesRead argument.toNat >>= fun read =>
        messageBack context.setting argument.toNat read.1 read.2.1 read.2.2.1 read.2.2.2.1
          read.2.2.2.2 := by
  unfold messageFront
  rw [bind_assoc]
  refine congrArg (popInteger .w32 >>= ·) (funext fun offset => ?_)
  rw [bind_assoc]
  refine congrArg (popInteger .w32 >>= ·) (funext fun address => ?_)
  rw [bind_assoc]
  refine congrArg (popInteger .w64 >>= ·) (funext fun index => ?_)
  dsimp only
  split
  · rfl
  · rw [bind_assoc]
    rfl

theorem message_rule (setting : Setting) (supply : Supply) (inbox : Inbox) :
    (Instruction.read_inbox_message inbox).execute setting supply =
      messageFrontRule setting.maxInboxMessagesRead inbox >>= fun read =>
        messageBackRule setting supply inbox read.1 read.2.1 read.2.2.1 := by
  unfold messageFrontRule
  rw [bind_assoc]
  refine congrArg (Execution.popInteger .w32 >>= ·) (funext fun offset => ?_)
  rw [bind_assoc]
  refine congrArg (Execution.popInteger .w32 >>= ·) (funext fun address => ?_)
  rw [bind_assoc]
  refine congrArg (Execution.popInteger .w64 >>= ·) (funext fun index => ?_)
  dsimp only
  split
  · rfl
  · rw [bind_assoc]
    refine congrArg (Execution.module >>= ·) (funext fun current => ?_)
    rw [bind_assoc]
    rfl

theorem follows_messageFront (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) {last : U256} {inbox : Inbox}
    {left : Bytes} :
    Follows mode (Popped mode state
        ((module.memory.shownWord (integerAt state.active.values 1)).bytes ++ left) 0)
      (messageFront last inbox.number) (messageFrontRule last inbox) fun a b shown now =>
        a = (b.1, b.2.1, b.2.2.1, b.2.2.2,
          cellPath (cells module.memory.content) (b.2.1.toNat / 32)) ∧
        module.memory.readWord b.2.1.toNat = some b.2.2.2 ∧ Popped mode state left 3 shown now := by
  unfold messageFront messageFrontRule
  refine (follows_popInteger (by decide) .w32).bind (fun offset offset' => ?_) fun _ => by run_grows
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 1) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  refine (follows_popInteger (by decide) .w32).bind (fun address address' => ?_) fun _ => by run_grows
  refine .assume (fact := address = address' ∧ state.active.values[1]? = some (.i32 address'))
    (fun _ _ h => ⟨h.1, h.2.1⟩) fun ⟨same, second⟩ => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 2) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  refine (follows_popInteger (by decide) .w64).bind (fun index index' => ?_) fun _ => by run_grows
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 3) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  dsimp only
  refine .failIf (and_congr_left fun _ => by cases inbox <;> decide)
    (fun _ _ h => h.stands.view) fun _ _ => ?_
  refine follows_module (fun _ _ h => h) fun module' here' => ?_
  cases here.symm.trans here'
  refine follows_readLeaf (left := left) standing here (fun _ => ?_) (fun content word => ?_)
    fun _ => by run_grows
  · rw [integerAt_eq second]
  · exact .pure fun _ _ h => ⟨rfl, word, h⟩

/-- The byte in front of the message is taken off. -/
theorem number_rest {size value : Nat} {proof proof' : Proof}
    (ran : Reading.number size proof = some (value, proof')) :
    proof'.rest = proof.rest.drop size := by
  obtain ⟨⟨bytes, proof1⟩, taken, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  unfold Reading.take at taken
  split at taken <;> cases taken
  rfl

/-- What the programs do from the message on, if the bytes that are left are these. -/
theorem follows_messageBack {β : Type} {setting : Setting} {inbox : Inbox} {offset address : BitVec 32}
    {index : BitVec 64} {word content bytes : Bytes} {path : List Hash32} {rule : Execution β}
    {good : Unit → β → Shown → Running → Prop} (long : inbox.headerSize ≤ content.length)
    (recorded : (setting.messageAccumulator index.toNat content inbox).bytes =
      (setting.accumulator inbox index.toNat).toBytes)
    (known : ¬ mode.honest →
      (setting.messageAccumulator index.toNat content inbox).Within mode.supplied)
    (rest : ReadMessage setting inbox index.toNat content bytes →
      Follows mode (Popped mode state [] 3)
        (deliver address.toNat word (bytes.extract offset.toNat (offset.toNat + 32)) path) rule good) :
    Follows mode (fun shown now => Popped mode state ((number 1 0).bytes ++ content) 3 shown now ∧
        shown.proof.rest.drop 1 = bytes)
      (messageBack setting inbox.number offset address index word path) rule good := by
  unfold messageBack
  refine Follows.read (before' := fun shown now => Popped mode state content 3 shown now ∧
    shown.proof.rest = bytes) () (fun shown now h => ?_) ?_ fun _ => by run_grows
  · have gives := gives_zero h.1.extra
    have run : (Reading.number 1 >>= fun byte => Reading.require (byte = 0)) shown.proof =
      (Reading.number 1 shown.proof).bind fun r => Reading.require (r.1 = 0) r.2 := rfl
    rw [run]
    cases ran : Reading.number 1 shown.proof with
    | none =>
      rw [ran] at gives
      exact gives
    | some r =>
      obtain ⟨byte, proof'⟩ := r
      rw [ran] at gives
      dsimp only [Option.bind]
      unfold Reading.require
      by_cases zero : byte = 0
      · rw [ite_eq_left zero]
        exact fun fair => ⟨rfl, { h.1 with
          stands := ⟨h.1.stands.view, h.1.stands.module⟩
          extra := fun mine => (gives fair mine).2 }, (number_rest ran).trans h.2⟩
      · rw [ite_eq_right zero]
        exact fun mine => zero (gives (fun no => absurd mine no) mine).1
  · have tail : Follows mode (fun shown now => Popped mode state content 3 shown now ∧
        shown.proof.rest = bytes)
        (read (.message setting inbox index.toNat offset.toNat) >>= fun piece =>
          deliver address.toNat word piece path) rule good := by
      refine Follows.read (before' := fun shown now => Popped mode state [] 3 shown now ∧
        ReadMessage setting inbox index.toNat content bytes)
        (bytes.extract offset.toNat (offset.toNat + 32)) (fun shown now h => ?_) ?_
          fun _ => by run_grows
      · have gives := gives_message (offset := offset.toNat) long recorded known h.1.extra
        rw [h.2] at gives
        revert gives
        cases Reading.message setting inbox index.toNat offset.toNat shown.proof with
        | none => exact id
        | some r =>
          intro gives fair
          obtain ⟨piece, rest, read⟩ := gives fair
          exact ⟨piece, { h.1 with
            stands := ⟨h.1.stands.view, h.1.stands.module⟩
            extra := rest }, read⟩
      · exact .assume (fun _ _ h => h.2) fun read =>
          (rest read).weaken (fun _ _ h => h.1) fun _ _ _ _ h => h
    cases inbox <;> exact tail

/-! ## The instruction -/

theorem rule_bind_eq {α β : Type} (rule : Execution α) (next : α → Execution β) (state : Running) :
    (rule >>= next).run.run state = (rule.run.run state).bind fun
      | (.ok a, state) => (next a).run.run state
      | (.error halt, state) => some (.error halt, state) := by
  change Option.bind _ _ = _
  congr 1
  funext r
  obtain ⟨_ | _, _⟩ := r <;> rfl

theorem push_defined (value : Value) (state : Running) :
    ∃ result after, (Execution.push value).run.run state = some (result, after) := by
  refine ⟨.ok (),
    withActive state { state.active with values := value :: state.active.values }, ?_⟩
  unfold Execution.push
  rw [rule_bind_eq, thread_run]
  exact setThread_run _ _

/-- The rule for a write is defined wherever a module runs. -/
theorem deliver_defined {address : Nat} {piece : Bytes}
    (here : state.modules[state.pc.module.toNat]? = some module) :
    ∃ result after, (Execution.deliver address piece).run.run state = some (result, after) := by
  have one : Execution.module.run.run state = some (.ok module, state) := by
    change (Execution.orInvalid state.modules[state.pc.module.toNat]?).run.run state = _
    rw [here]
    rfl
  unfold Execution.deliver
  rw [rule_bind_eq, one]
  dsimp only [Option.bind]
  rw [rule_bind_eq]
  cases module.memory.write address piece with
  | none => exact ⟨_, _, rfl⟩
  | some memory => exact push_defined _ _

/-- The programs accept only what the rule gives for a message that the Bridge cannot tell from the
one in the supply. They accept an honest proof, and then the message is that of the supply. -/
theorem Carried.read_inbox_message (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) {inbox : Inbox}
    (known : ¬ mode.honest → (supply.commitment context.setting).Within mode.supplied)
    {result : Except Halt Unit} {after : Running}
    (ran : ((Instruction.read_inbox_message inbox).execute context.setting supply).run.run state =
      some (result, after)) :
    CarriedBy mode context
      (fun other => (mode.honest → other = supply) ∧ (¬ mode.honest → SameSupply supply other))
      ((Instruction.read_inbox_message inbox).shown state module supply blobProof).bytes state
      (.read_inbox_message inbox) := by
  refine ⟨.read_inbox_message, rfl, fun shown start => ?_⟩
  have argument : (Instruction.read_inbox_message inbox).argument.digest.toNat = inbox.number :=
    number_digest (by cases inbox <;> decide)
  rw [message_run, argument, run_bind_eq]
  rw [message_rule, rule_bind_eq] at ran
  obtain ⟨⟨middle, between⟩, one, two⟩ := Option.bind_eq_some_iff.mp ran
  have extra : ((Instruction.read_inbox_message inbox).shown state module supply blobProof).bytes =
      (module.memory.shownWord (integerAt state.active.values 1)).bytes ++ ((number 1 0).bytes ++
        (match supply with
          | .message _ _ content => Commitment.raw content
          | _ => .raw []).bytes) := by
    unfold Instruction.shown
    dsimp only
    rw [Commitment.bytes_append, Commitment.bytes_append, List.append_assoc]
    cases supply <;> rfl
  rw [extra] at start
  have front := follows_messageFront standing here shown state start middle between one
  cases first : (messageFront context.setting.maxInboxMessagesRead inbox.number).run.run shown with
  | none =>
    rw [first] at front
    exact front
  | some r =>
    obtain ⟨answer, shown1⟩ := r
    rw [first] at front
    dsimp only [Option.bind]
    cases answer with
    | error halt =>
      intro fair
      have front := front fair
      cases middle with
      | ok _ => exact front.elim
      | error halt' =>
        obtain ⟨other, same⟩ : ∃ other, (mode.honest → other = supply) ∧
            (¬ mode.honest → SameSupply supply other) := by
          by_cases mine : mode.honest
          · exact ⟨supply, fun _ => rfl, fun no => absurd mine no⟩
          · obtain ⟨other, same⟩ := SameSupply.exists supply
            exact ⟨other, fun h => absurd h mine, fun _ => same⟩
        refine ⟨other, same, .error halt', between, ?_, front⟩
        rw [message_rule, rule_bind_eq, one]
        rfl
    | ok a =>
      dsimp only
      -- What the first part gives holds if the strings are known in the end.
      by_cases fair : mode.Fair shown1.proof
      case neg =>
        have dishonest : ¬ mode.honest := fun mine => fair fun no => absurd mine no
        split
        · exact dishonest
        · rename_i answer shown2 rest
          intro fair2
          have grows : Run.Grows (messageBack context.setting inbox.number a.1 a.2.1 a.2.2.1
              a.2.2.2.1 a.2.2.2.2) := by
            unfold messageBack
            run_grows
          exact absurd (fair2.before (grows _ _ _ rest)) fair
      have front := front fair
      cases middle with
      | error _ => exact front.elim
      | ok b =>
        obtain ⟨same, word, popped⟩ := front
        obtain ⟨offset, address, index, content⟩ := b
        cases same
        dsimp only at word two ⊢
        cases supply with
        | message suppliedInbox suppliedIndex message =>
          unfold messageBackRule at two
          dsimp only at two
          split at two
          · cases two
          rename_i right
          obtain ⟨rfl, rfl⟩ := not_or.mp right |>.imp not_not.mp not_not.mp
          split at two
          · cases two
          rename_i long
          split at two
          · cases two
          rename_i recorded
          have long := Nat.le_of_not_lt long
          have recorded := not_not.mp recorded
          have back := fun {β} {rule : Execution β} {good} rest =>
            follows_messageBack (rule := rule) (good := good) (offset := offset)
              (address := address) (word := content)
              (path := cellPath (cells module.memory.content) (address.toNat / 32))
              long recorded known rest shown1 between ⟨popped, rfl⟩
          by_cases read : ReadMessage context.setting suppliedInbox suppliedIndex.toNat message
            (shown1.proof.rest.drop 1)
          · have here' : between.modules[between.pc.module.toNat]? = some module := by
              rw [popped.modules, popped.pc]
              exact here
            obtain ⟨result', after', defined⟩ := deliver_defined (address := address.toNat)
              (piece := (shown1.proof.rest.drop 1).extract offset.toNat (offset.toNat + 32)) here'
            have back := back (good := Done) (fun _ => follows_deliver standing here word (by
              rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
              exact List.length_take_le _ _)) result' after' defined
            split
            · rename_i none
              rwa [none] at back
            · rename_i answer shown2 some
              rw [some] at back
              intro fair2
              refine ⟨.message suppliedInbox suppliedIndex (shown1.proof.rest.drop 1),
                ⟨fun mine => ?_, fun _ => ⟨_, rfl, read.same⟩⟩, result', after', ?_, back fair2⟩
              · rw [popped.extra mine]
                rfl
              rw [message_rule, rule_bind_eq, one]
              dsimp only [Option.bind]
              unfold messageBackRule
              dsimp only
              have recorded' : ¬ ((Supply.message suppliedInbox suppliedIndex
                (shown1.proof.rest.drop 1)).commitment context.setting).bytes ≠
                  (context.setting.accumulator suppliedInbox suppliedIndex.toNat).toBytes :=
                not_not_intro read.recorded
              rw [ite_eq_right (not_or.mpr ⟨not_not_intro rfl, not_not_intro rfl⟩),
                ite_eq_right (Nat.not_lt_of_le read.long),
                ite_eq_right recorded']
              exact defined
          · have back := back (rule := pure ()) (good := fun _ _ _ _ => False)
              (fun h => absurd h read) (.ok ()) between rfl
            split
            · rename_i none
              rwa [none] at back
            · rename_i answer shown2 some
              rw [some] at back
              intro fair2
              have := back fair2
              cases answer <;> exact this.elim
        | _ => cases two

/-! ## What the programs ask the Bridge -/

/-- After the bytes of a message have been read, the questions about it are noted. -/
theorem message_questions {setting : Setting} {inbox : Inbox} {index offset : Nat} {proof : Proof}
    {piece : Bytes} {proof' : Proof}
    (ran : Reading.message setting inbox index offset proof = some (piece, proof')) :
    proof'.questions = questions inbox index proof.rest ++ proof.questions := by
  obtain ⟨⟨_, proof2⟩, two, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, proof3⟩, three, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  have first : proof2.questions = proof.questions := by
    have := Reading.Quiet.require _ _ _ two
    exact this
  have same := (Reading.Quiet.compare _ _ _ three).trans first
  exact congrArg (questions inbox index proof.rest ++ ·) same

/-- What a read gives, and what it leaves of the proof. -/
theorem read_run {α : Type} (part : Reading α) (shown : Shown) :
    (read part).run.run shown = (part shown.proof).map fun r =>
      (.ok r.1, { shown with proof := r.2 }) := by
  change (Check.orRefuse (part shown.proof) >>= fun r => _).run.run shown = _
  cases part shown.proof <;> rfl

/-- From the message on, the programs ask about the bytes that they read. -/
theorem messageBack_questions {setting : Setting} {inbox : Inbox} {offset address : BitVec 32}
    {index : BitVec 64} {word content : Bytes} {path : List Hash32} {shown shown' : Shown}
    {answer : Except Halt Unit} (rest : shown.proof.rest = (number 1 0).bytes ++ content)
    (ran : (messageBack setting inbox.number offset address index word path).run.run shown =
      some (answer, shown')) :
    shown'.proof.questions = questions inbox index.toNat content ++ shown.proof.questions := by
  have ran : (read (Reading.number 1 >>= fun byte => Reading.require (byte = 0)) >>= fun _ =>
      read (.message setting inbox index.toNat offset.toNat) >>= fun piece =>
        deliver address.toNat word piece path).run.run shown = some (answer, shown') := by
    cases inbox <;> exact ran
  rw [run_bind_eq, read_run] at ran
  obtain ⟨⟨first, shown1⟩, one, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, proof1⟩, zero, eq⟩ := Option.map_eq_some_iff.mp one
  cases eq
  have quiet := Reading.Quiet.bind .number (fun _ => .require) _ _ _ zero
  obtain ⟨⟨byte, proof2⟩, taken, asked⟩ := Option.bind_eq_some_iff.mp zero
  have same : proof1 = proof2 := by
    have asked : (if byte = 0 then pure () else Reading.refuse : Reading Unit) proof2 =
      some ((), proof1) := asked
    by_cases zero : byte = 0
    · rw [ite_eq_left zero] at asked
      cases asked
      rfl
    · rw [ite_eq_right zero] at asked
      cases asked
  have left : proof1.rest = content := by
    rw [same, number_rest taken, rest]
    rfl
  dsimp only at ran
  rw [run_bind_eq, read_run] at ran
  obtain ⟨⟨second, shown2⟩, two, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨piece, proof3⟩, message, eq⟩ := Option.map_eq_some_iff.mp two
  cases eq
  have asks := message_questions message
  rw [Run.Quiet.deliver _ _ _ ran, asks, left, quiet]

/-- With an honest proof the programs ask the Bridge about the message of the supply, or about
nothing if the instruction fails before it reads the message. -/
theorem read_inbox_message_questions (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) (honest : mode.honest)
    {inbox suppliedInbox : Inbox} {index : BitVec 64} {content : Bytes}
    {result : Except Halt Unit} {after : Running}
    (rule : ((Instruction.read_inbox_message inbox).execute context.setting
      (.message suppliedInbox index content)).run.run state = some (result, after))
    {shown shown' : Shown} {answer : Except Halt Unit}
    (start : Popped mode state ((Instruction.read_inbox_message inbox).shown state module
      (.message suppliedInbox index content) blobProof).bytes 0 shown state)
    (ran : (Operation.run context (Instruction.read_inbox_message inbox).argument.digest
      .read_inbox_message).run.run shown = some (answer, shown')) :
    shown'.proof.questions = shown.proof.questions ∨ shown'.proof.questions =
      questions suppliedInbox index.toNat content ++ shown.proof.questions := by
  have argument : (Instruction.read_inbox_message inbox).argument.digest.toNat = inbox.number :=
    number_digest (by cases inbox <;> decide)
  rw [message_run, argument, run_bind_eq] at ran
  rw [message_rule, rule_bind_eq] at rule
  obtain ⟨⟨middle, between⟩, one, two⟩ := Option.bind_eq_some_iff.mp rule
  have extra : ((Instruction.read_inbox_message inbox).shown state module
      (.message suppliedInbox index content) blobProof).bytes =
      (module.memory.shownWord (integerAt state.active.values 1)).bytes ++
        ((number 1 0).bytes ++ content) := by
    unfold Instruction.shown
    dsimp only
    rw [Commitment.bytes_append, Commitment.bytes_append, List.append_assoc]
    rfl
  rw [extra] at start
  have front := follows_messageFront standing here shown state start middle between one
  obtain ⟨⟨first, shown1⟩, firstRan, ran⟩ := Option.bind_eq_some_iff.mp ran
  have quiet : Run.Quiet (messageFront context.setting.maxInboxMessagesRead inbox.number) := by
    unfold messageFront
    refine .bind .popInteger fun _ => .bind .popInteger fun _ => .bind .popInteger fun _ => ?_
    dsimp only
    split
    · exact .bind .trap fun _ => .bind .readLeaf fun _ => .pure
    · exact .bind .readLeaf fun _ => .pure
  have before := quiet _ _ _ firstRan
  rw [firstRan] at front
  have front := front fun no => absurd honest no
  cases first with
  | error halt =>
    cases ran
    exact .inl before
  | ok a =>
    cases middle with
    | error _ => exact front.elim
    | ok b =>
      obtain ⟨rfl, -, popped⟩ := front
      unfold messageBackRule at two
      dsimp only at two ran
      split at two
      · cases two
      rename_i right
      obtain ⟨rfl, rfl⟩ := not_or.mp right |>.imp not_not.mp not_not.mp
      rw [← before]
      exact .inr (messageBack_questions (popped.extra honest) ran)

end Blanc.Nitro.Check
