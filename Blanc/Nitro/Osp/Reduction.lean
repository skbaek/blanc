import Blanc.Nitro.Check.Model
import Blanc.Nitro.Osp.Terms
import Blanc.Nitro.Wavm.WitnessSize

/-!
# From the two programs and one model to the headlines

Internal. `Check.check` is what both programs do with the bytes of a proof. This file says what is
to be proved about each program (`Verifier.OnlyChecked`, `Verifier.ReturnsChecked`) and about the
model (`Check.IsSound`, `Check.IsComplete`), and proves that this is enough for
`proveOneStep_sound` and `proveOneStep_complete`.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Chain.CallView Check

/-- What does not depend on the proof, for each program. -/
def Verifier.context (setting : Setting) (verifier : Verifier) : Context where
  setting
  start := (modulesRoot setting.program).digest
  full := match verifier with
    | .deployed => 0
    | .native => (2 ^ 32 : Nat).toU256

/-- What a program has compared, it has worked out in the call. -/
structure Found (call : Jaune.Frame) (checked : Checked) : Prop where
  opened : ∀ string ∈ checked.opened, string ∈ (activity call).filterMap hashInput?
  sha256 : ∀ input ∈ checked.sha256, ∃ item ∈ activity call, Accepts 0x02 input item
  points : ∀ input ∈ checked.points, ∃ item ∈ activity call, Accepts 0x0A input item

/-- The check asks the Bridge for this accumulator. -/
def Check.Checked.AsksAbout (checked : Checked) (inbox : Inbox) (index : Nat) : Prop :=
  ∃ question ∈ checked.questions, question.1 = inbox ∧ question.2.toNat = index

/-- What is counted is within the bounds of an honest proof. -/
structure Check.Checked.Short (checked : Checked) : Prop where
  taken : checked.taken ≤ 9200
  folds : checked.folds ≤ 330
  values : checked.values ≤ 4

/-- `BridgeAnswers` for the accumulators that `about` holds of. -/
def BridgeAnswersAbout (verifier : Verifier) (setting : Setting) (bridge : Address)
    (about : Inbox → Nat → Prop) (call : Jaune.Frame) : Prop :=
  DoesNotDelegate call.checkpoint.world bridge ∧
    ∀ made inside after, .call made inside after ∈ activity call →
      ∀ inbox index, about inbox index.toNat →
        AsksAccumulator (verifier.asker call.message.context.recipient) bridge inbox index made →
          15000 ≤ made.message.gas ∧ 1 ≤ made.message.context.depthLeft →
            ReturnsWithin 15000 made.message made.result
              (setting.accumulator inbox index.toNat).toBytes

/-! ## What is to be proved about each program -/

/-- A program returns only what the check gives for some proof bytes. These are those of the call,
except that a call with `2 ^ 256` bytes of input or more, which no transaction can make, shows the
program fewer of them. -/
def Verifier.OnlyChecked (verifier : Verifier) : Prop :=
  ∀ {call : Jaune.Frame} {setting : Setting} {bridge : Address} {step : Nat} {machine : Machine}
    {proof output : Bytes},
    verifier.AskedForStep call (proveOneStepInput setting bridge step machine proof) →
    step ≤ lastStep →
    BridgeIsTruthful verifier setting bridge call →
    replyBytes? (outcome call) = some output →
      ∃ read checked,
        check (verifier.context setting) step machine.commitment.digest read = some checked ∧
          output = checked.after.toBytes ∧ Found call checked

/-- A program returns what the check gives, if this is within the bounds of an honest proof. -/
def Verifier.ReturnsChecked (verifier : Verifier) : Prop :=
  ∀ {call : Jaune.Frame} {setting : Setting} {bridge : Address} {step : Nat} {machine : Machine}
    {proof : Bytes} {checked : Checked},
    verifier.AskedForStep call (proveOneStepInput setting bridge step machine proof) →
    step ≤ lastStep →
    BridgeAnswersAbout verifier setting bridge checked.AsksAbout call →
    check (verifier.context setting) step machine.commitment.digest proof = some checked →
    checked.Short →
    verifier.stepGas proof.length ≤ call.message.gas → call.message.gas < 2 ^ 64 →
    verifier.stepDepth ≤ call.message.context.depthLeft →
      ReturnsWithin (verifier.stepGas proof.length) call.message (outcome call)
        checked.after.toBytes

/-! ## What is to be proved about the model -/

/-- What the check gives is right, unless one of the strings that it compared has a coincidence. -/
def Check.IsSound : Prop :=
  ∀ {context : Context} {step : Nat} {machine : Machine} {supply : Supply} {read : Bytes}
    {checked : Checked},
    context.start = (modulesRoot context.setting.program).digest →
    check context step machine.commitment.digest read = some checked →
    (machine.next context.setting step supply).isSome →
    machine.WellFormed →
    NoCollision (· ∈ checked.opened ++ machine.commitment.hashed ++
      (supply.commitment context.setting).hashed) →
    NoZero (· ∈ checked.opened ++ machine.commitment.hashed) →
    WaitingPresent False step machine →
    (∀ content, supply = .preimage content → ∀ input ∈ checked.sha256,
      Bytes.sha256 input = Bytes.sha256 content → input = content) →
    (∀ input ∈ checked.points, ∀ index < 4096,
      input.extract 32 64 = wordOf (Nitro.blobPoint index) →
      input.extract 64 96 = (context.setting.blob (Bytes.toU256 (input.take 32))).extract
        (32 * index) (32 * index + 32)) →
      ∃ padding after,
        machine.next context.setting step (supply.withSenderPadding padding) = some after ∧
          checked.after.toBytes = after.commitment.bytes

/-- The check accepts the proof of an honest party. -/
def Check.IsComplete : Prop :=
  ∀ {context : Context} {step : Nat} {machine after : Machine} {supply : Supply}
    {blobProof : Bytes},
    context.start = (modulesRoot context.setting.program).digest →
    machine.next context.setting step supply = some after →
    machine.WellFormed → machine.IndicesFit →
    machine.PreimageIsProvable step supply blobProof →
    HonestHashes step machine after →
      ∃ checked, check context step machine.commitment.digest
          (machine.witness step supply blobProof).bytes = some checked ∧
        checked.after.toBytes = after.commitment.bytes ∧ checked.Short ∧
          ∀ inbox index, checked.AsksAbout inbox index → supply.AsksAbout inbox index

/-! ## The headlines follow -/

theorem next_step_le {setting : Setting} {step : Nat} {supply : Supply} {machine after : Machine}
    (rule : machine.next setting step supply = some after) : step ≤ lastStep := by
  unfold Machine.next at rule
  split at rule
  · cases rule
  · exact Nat.not_lt.mp ‹_›

theorem BridgeAnswers.about {verifier : Verifier} {setting : Setting} {bridge : Address}
    {supply : Supply} {about : Inbox → Nat → Prop} {call : Jaune.Frame}
    (answers : BridgeAnswers verifier setting bridge supply call)
    (needed : ∀ inbox index, about inbox index → supply.AsksAbout inbox index) :
    BridgeAnswersAbout verifier setting bridge about call :=
  ⟨answers.1, fun made inside after listed inbox index about =>
    answers.2 made inside after listed inbox index (needed _ _ about)⟩

/-- `proveOneStep_sound`, from the program and the model. -/
theorem sound_of_checked {verifier : Verifier} (program : verifier.OnlyChecked)
    (model : Check.IsSound) {call : Jaune.Frame} {setting : Setting} {bridge : Address}
    {step : Nat} {machine : Machine} {supply : Supply} {proof output : Bytes}
    (asked : verifier.AskedForStep call (proveOneStepInput setting bridge step machine proof))
    (defined : (machine.next setting step supply).isSome) (wellFormed : machine.WellFormed)
    (bridgeIsTruthful : BridgeIsTruthful verifier setting bridge call)
    (cryptographyHolds : CryptographyHolds setting step machine supply call)
    (returned : replyBytes? (outcome call) = some output) :
    ∃ padding,
      (machine.next setting step (supply.withSenderPadding padding)).map Machine.hash =
        some output := by
  obtain ⟨_, rule⟩ := Option.isSome_iff_exists.mp defined
  obtain ⟨read, checked, checks, rfl, found⟩ :=
    program asked (next_step_le rule) bridgeIsTruthful returned
  have opened : checked.opened ++ machine.commitment.hashed ⊆ openingStrings machine call :=
    List.append_subset.mpr
      ⟨fun string mem => List.mem_append_left _ (found.opened string mem),
       fun _ mem => List.mem_append_right _ mem⟩
  have all : checked.opened ++ machine.commitment.hashed ++ (supply.commitment setting).hashed ⊆
      hashedStrings setting machine supply call :=
    List.append_subset.mpr
      ⟨fun _ mem => List.mem_append_left _ (opened mem), fun _ mem => List.mem_append_right _ mem⟩
  obtain ⟨padding, after, rule', same⟩ := model (context := verifier.context setting) rfl checks
    defined wellFormed
    (fun first second h h' => cryptographyHolds.keccak first second (all h) (all h'))
    (fun string mem => cryptographyHolds.nonzero string (opened mem))
    cryptographyHolds.waiting
    (fun content eq input mem => cryptographyHolds.sha256 content eq input (found.sha256 input mem))
    (fun input mem => cryptographyHolds.kzg input (found.points input mem))
  refine ⟨padding, ?_⟩
  change machine.next setting step _ = _ at rule'
  rw [rule', same]
  rfl

/-- `proveOneStep_complete`, from the program and the model. -/
theorem complete_of_checked {verifier : Verifier} (program : verifier.ReturnsChecked)
    (model : Check.IsComplete) {call : Jaune.Frame} {setting : Setting} {bridge : Address}
    {step : Nat} {machine after : Machine} {supply : Supply} {blobProof : Bytes}
    (asked : verifier.AskedForStep call (proveOneStepInput setting bridge step machine
      (machine.witness step supply blobProof).bytes))
    (rule : machine.next setting step supply = some after)
    (sizes : machine.WellFormed ∧ machine.IndicesFit)
    (readable : BridgeAnswers verifier setting bridge supply call ∧
      machine.PreimageIsProvable step supply blobProof)
    (honestHashes : HonestHashes step machine after)
    (resources : (verifier.stepGas (machine.witness step supply blobProof).bytes.length ≤
      call.message.gas ∧ call.message.gas < 2 ^ 64) ∧
        verifier.stepDepth ≤ call.message.context.depthLeft) :
    ReturnsWithin (verifier.stepGas (machine.witness step supply blobProof).bytes.length)
      call.message (outcome call) after.hash := by
  obtain ⟨checked, checks, same, short, questions⟩ := model (context := verifier.context setting) rfl
    rule sizes.1 sizes.2 readable.2 honestHashes
  have returned := program asked (next_step_le rule) (readable.1.about questions) checks short
    resources.1.1 resources.1.2 resources.2
  rw [same] at returned
  exact returned

end Blanc.Nitro
