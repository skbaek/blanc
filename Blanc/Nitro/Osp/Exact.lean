import Blanc.Nitro.Osp.Headline

/-!
# Where a verifier returns only one hash

`proveOneStep_sound` leaves open which 12 bytes are in front of the sender's address of a delayed
message. `proveOneStep_sound_exact` says that this can matter only if the supply is such a message
and the number on top of the stack is below 13, which is the offset of a step that reads a message.
In every other case the verifier returns the hash of the next machine or nothing.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Chain.CallView Execution

/-- What follows a part of an instruction matters only for what the part gives. -/
private theorem bind_run_congr {α β : Type} {action : Execution α} {next next' : α → Execution β}
    {state : Running}
    (same : ∀ x after, action.run state = some (.ok x, after) →
      (next x).run after = (next' x).run after) :
    (action >>= next).run state = (action >>= next').run state := by
  change (action.run state >>= fun p => _) = (action.run state >>= fun p => _)
  rcases ran : action.run state with _ | ⟨_ | x, after⟩
  · rfl
  · rfl
  · exact same x after ran

/-- The number that is popped is the one on top of the stack. -/
private theorem popped {state after : Running} {x : BitVec 32}
    (ran : (popInteger .w32).run state = some (.ok x, after)) :
    x.toNat = integerAt state.active.values 0 := by
  change ((match state.active.values with
      | [] => invalid
      | top :: below =>
        setThread { state.active with values := below } >>= fun _ => pure top : Execution Value) >>=
      fun value => match value with
        | .i32 x => pure x
        | _ => invalid).run state = _ at ran
  generalize state.active.values = values at ran ⊢
  cases values with
  | nil => cases ran
  | cons top below =>
    have set : ∀ thread, ∃ state', (setThread thread).run state = some (.ok (), state') := by
      intro thread
      change ∃ state', (match state.recovery with
        | none => set { state with main := thread }
        | some _ => set { state with cothreads := thread :: state.cothreads.tail } :
          Execution Unit).run state = _
      cases state.recovery <;> exact ⟨_, rfl⟩
    obtain ⟨_, eq⟩ := set { state.active with values := below }
    change (((setThread { state.active with values := below }).run state >>= _) >>= _) = _ at ran
    rw [eq] at ran
    cases top <;> cases ran
    rfl

/-- The bytes of a delayed message with other bytes in front of the sender's address. -/
private abbrev padded (padding : Vector UInt8 12) (content : Bytes) : Bytes :=
  content.take 1 ++ padding.toList ++ content.drop 13

private theorem drop_padded {padding : Vector UInt8 12} {content : Bytes} {offset : Nat}
    (long : 13 ≤ content.length) (far : 13 ≤ offset) :
    (padded padding content).drop offset = content.drop offset := by
  have front : (content.take 1 ++ padding.toList).length = 13 := by
    rw [List.length_append, List.length_take, Vector.length_toList]
    omega
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le far
  rw [← List.drop_drop, ← List.drop_drop, padded, List.drop_left' front]

private theorem extract_padded {padding : Vector UInt8 12} {content : Bytes} {offset stop : Nat}
    (long : 13 ≤ content.length) (far : 13 ≤ offset) :
    (padded padding content).extract offset stop = content.extract offset stop := by
  rw [List.extract_eq_take_drop, List.extract_eq_take_drop, drop_padded long far]

private theorem length_padded {padding : Vector UInt8 12} {content : Bytes} :
    (padded padding content).length = min 1 content.length + 12 + (content.length - 13) := by
  rw [padded, List.length_append, List.length_append, List.length_take, List.length_drop,
    Vector.length_toList]

/-- The Bridge's accumulator does not cover these bytes. -/
private theorem accumulator_padded {setting : Setting} {padding : Vector UInt8 12} {index : Nat}
    {content : Bytes} (long : 13 ≤ content.length) :
    setting.messageAccumulator index (padded padding content) .delayed =
      setting.messageAccumulator index content .delayed := by
  have first : (padded padding content).extract 0 1 = content.extract 0 1 := by
    rw [List.extract_eq_take_drop, List.extract_eq_take_drop, List.drop_zero, List.drop_zero,
      padded, List.append_assoc, List.take_append_of_le_length (by rw [List.length_take]; omega),
      List.take_take]
    rfl
  unfold Setting.messageAccumulator
  dsimp only
  rw [first, extract_padded long (Nat.le_refl _), drop_padded long (by decide)]

/--
The step reads none of the 12 bytes in front of the sender's address of a delayed message. If it
reads such a message, the offset that it reads from is on top of the stack.
-/
def Machine.PassesSender (machine : Machine) (supply : Supply) : Prop :=
  ∀ index content state, supply = .message .delayed index content → machine = .running state →
    13 ≤ integerAt state.active.values 0

private theorem execute_padded {setting : Setting} {padding : Vector UInt8 12} {index : BitVec 64}
    {content : Bytes} {instruction : Instruction} {state : Running}
    (far : 13 ≤ integerAt state.active.values 0) :
    (instruction.execute setting (.message .delayed index (padded padding content))).run state =
      (instruction.execute setting (.message .delayed index content)).run state := by
  cases instruction
  case read_inbox_message inbox =>
    refine bind_run_congr fun x after ran => ?_
    have far := (popped ran).symm ▸ far
    refine congrArg (fun next : Execution Unit => next.run after) ?_
    refine congrArg _ (funext fun address => congrArg _ (funext fun number => ?_))
    have stop : ∀ {α β : Type} (next : α → Execution β), (invalid >>= next) = invalid :=
      fun _ => rfl
    have short' : (padded padding content).length < 113 ↔ content.length < 113 := by
      rw [length_padded]
      omega
    by_cases same : Inbox.delayed ≠ inbox ∨ index ≠ number
    · simp only [ite_eq_left same, stop]
    · obtain ⟨rfl, rfl⟩ := not_or.mp same |>.imp Classical.not_not.mp Classical.not_not.mp
      by_cases short : content.length < 113
      · simp only [Inbox.headerSize, ite_eq_left short, ite_eq_left (short'.mpr short), stop]
      · have long : 13 ≤ content.length := by omega
        have known : (Supply.message .delayed index (padded padding content)).commitment setting =
            (Supply.message .delayed index content).commitment setting := accumulator_padded long
        simp only [Inbox.headerSize, same, short, mt short'.mp short, reduceIte, known,
          extract_padded long far]
  all_goals rfl

/-- If a step does not read the bytes in front of the sender's address, they do not matter to it. -/
theorem Machine.next_withSenderPadding {setting : Setting} {step : Nat} {supply : Supply}
    {machine : Machine} (passes : machine.PassesSender supply) (padding : Vector UInt8 12) :
    machine.next setting step (supply.withSenderPadding padding) =
      machine.next setting step supply := by
  unfold Supply.withSenderPadding
  split
  · rename_i index content
    cases machine with
    | finished _ => rfl
    | errored _ => rfl
    | running state =>
      have far := passes index content state rfl rfl
      have same : state.next setting
          (.message .delayed index (content.take 1 ++ padding.toList ++ content.drop 13)) =
            state.next setting (.message .delayed index content) := by
        unfold Running.next
        refine congrArg _ (funext fun instruction => ?_)
        refine congrArg (· >>= _) (bind_run_congr fun _ after ran => execute_padded ?_)
        by_cases small : state.pc.instruction.toNat + 1 < 2 ^ 32
        · have one : addIndex state.pc.instruction 1 = pure (state.pc.instruction + 1) :=
            ite_eq_left small
          dsimp only at ran
          rw [one] at ran
          cases ran
          exact far
        · have one : addIndex state.pc.instruction 1 = invalid := ite_eq_right small
          dsimp only at ran
          rw [one] at ran
          cases ran
      unfold Machine.next
      dsimp only
      rw [same]
  · rfl

/--
Unless the step reads one of the 12 bytes in front of the sender's address of a delayed message, a
verifier returns nothing but the hash of the next machine.
-/
theorem proveOneStep_sound_exact
    {verifier : Verifier} {call : Jaune.Frame} {setting : Setting} {bridge : Address} {step : Nat}
    {machine after : Machine} {supply : Supply} {proof output : Bytes}
    (asked : verifier.AskedForStep call (proveOneStepInput setting bridge step machine proof))
    (rule : machine.next setting step supply = some after)
    (wellFormed : machine.WellFormed)
    (bridgeIsTruthful : BridgeIsTruthful verifier setting bridge call)
    (cryptographyHolds : CryptographyHolds setting machine supply call)
    (returned : replyBytes? (outcome call) = some output)
    (passes : machine.PassesSender supply) :
    output = after.hash := by
  obtain ⟨padding, right⟩ := proveOneStep_sound asked (by rw [rule]; rfl) wellFormed
    bridgeIsTruthful cryptographyHolds returned
  rw [Machine.next_withSenderPadding passes, rule] at right
  exact (Option.some.inj right).symm

/-! ## The canonical delayed message -/

/--
Keep the first byte and all bytes from offset 13 on. Put twelve zero bytes at offsets [1, 13).
-/
def Supply.canonicalDelayed (index : BitVec 64) (content : Bytes) : Supply :=
  Supply.withSenderPadding (Vector.replicate 12 0) (.message .delayed index content)

/--
Zero padding leaves the Bridge accumulator of a delayed message unchanged.
-/
theorem Supply.canonicalDelayed_commitment (setting : Setting) (index : BitVec 64)
    (content : Bytes) (long : 13 ≤ content.length) :
    (canonicalDelayed index content).commitment setting =
      (message .delayed index content).commitment setting :=
  accumulator_padded long

/--
For the canonical delayed message, the honest proof returns the commitment computed with zeros
at offsets [1, 13). No blob proof or premise about a preimage is needed.
-/
theorem proveOneStep_complete_delayed
    {verifier : Verifier} {call : Jaune.Frame} {setting : Setting} {bridge : Address} {step : Nat}
    {machine after : Machine} {index : BitVec 64} {content : Bytes}
    (asked : verifier.AskedForStep call (proveOneStepInput setting bridge step machine
      (machine.witness step (.canonicalDelayed index content) []).bytes))
    (rule : machine.next setting step (.canonicalDelayed index content) = some after)
    (sizes : machine.WellFormed ∧ machine.IndicesFit)
    (answers : BridgeAnswers verifier setting bridge (.canonicalDelayed index content) call)
    (noCollision : NoKeccakCollision (machine.commitment.hashed ++ after.commitment.hashed))
    (resources :
      (verifier.stepGas (machine.witness step (.canonicalDelayed index content) []).bytes.length ≤
          call.message.gas ∧ call.message.gas < 2 ^ 64) ∧
        verifier.stepDepth ≤ call.message.context.depthLeft) :
    ReturnsWithin
      (verifier.stepGas (machine.witness step (.canonicalDelayed index content) []).bytes.length)
      call.message (outcome call) after.hash :=
  proveOneStep_complete asked rule sizes
    ⟨answers, fun _ _ _ _ _ supplied => nomatch supplied⟩ noCollision resources

end Blanc.Nitro
