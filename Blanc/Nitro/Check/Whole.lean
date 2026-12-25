import Blanc.Nitro.Check.Cells
import Blanc.Nitro.Check.Grow
import Blanc.Nitro.Check.Right
import Blanc.Nitro.Check.State

/-!
# The whole check is right

`gives_step`: for a machine that the rule gives a next one for, the programs return its commitment
or nothing, and they return something for the proof of an honest party. What is asked for each
instruction is `CarriedBy`.
-/

namespace Blanc.Nitro.Check

open Jaune

variable {mode : Mode} {context : Context}

/-! ## The three kinds of machine -/

/-- How many bytes are hashed for a running machine. -/
theorem View.commitment_eq {view : View} {whole : Commitment} (made : view.commitment = some whole) :
    ∃ content, whole = .keccak content ∧ content.bytes.length = 220 := by
  unfold View.commitment at made
  obtain ⟨values, valuesMade, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨frames, framesMade, made⟩ := Option.bind_eq_some_iff.mp made
  cases made
  have tag : (Commitment.raw (Chain.asciiBytes "Machine running:")).bytes.length = 16 := by
    decide +kernel
  refine ⟨_, rfl, ?_⟩
  simp only [Commitment.length_append, length_word, length_number, tag,
    Others.length_commitment valuesMade, Others.length_commitment framesMade,
    Window.length_commitment]

theorem running_length (state : Running) :
    ("Machine running:" ++ state.stackHashes ++ state.rest : Commitment).bytes.length = 220 := by
  have tag : (Commitment.raw (Chain.asciiBytes "Machine running:")).bytes.length = 16 := by
    decide +kernel
  have recovery : (recoveryWord state.recovery).bytes.length = 32 := by
    cases state.recovery with
    | none => rfl
    | some _ => exact length_number _ _
  have values : (valuesHash state.internalStack).bytes.length = 32 := length_valuesHash _
  have globalState : state.globalState.commitment.bytes.length = 32 := Commitment.length_keccak _
  unfold Running.stackHashes Running.rest
  simp only [Commitment.length_append, length_number, tag, length_threadsHash, values, globalState,
    recovery, length_modulesRoot]

theorem finished_length (content : Commitment) (length : content.bytes.length = 32) :
    ("Machine finished:" ++ content : Commitment).bytes.length = 49 := by
  have tag : (Commitment.raw (Chain.asciiBytes "Machine finished:")).bytes.length = 17 := by
    decide +kernel
  rw [Commitment.length_append, tag, length]

theorem errored_length (content : Commitment) (length : content.bytes.length = 32) :
    ("Machine errored:" ++ content : Commitment).bytes.length = 48 := by
  have tag : (Commitment.raw (Chain.asciiBytes "Machine errored:")).bytes.length = 16 := by
    decide +kernel
  rw [Commitment.length_append, tag, length]

/-- The status byte that belongs to a machine. -/
def statusOf : Machine → Nat
  | .running _ => 0
  | .finished _ => 1
  | .errored _ => 2

/-- How many bytes are hashed for a machine with a status. -/
def hashedLength : Nat → Nat
  | 0 => 220
  | 1 => 49
  | _ => 48

theorem machine_content (machine : Machine) : ∃ content, machine.commitment = .keccak content ∧
    content.bytes.length = hashedLength (statusOf machine) := by
  cases machine with
  | running state => exact ⟨_, rfl, running_length state⟩
  | finished _ => exact ⟨_, rfl, finished_length _ (Commitment.length_keccak _)⟩
  | errored _ => exact ⟨_, rfl, errored_length _ (Commitment.length_keccak _)⟩

/-- What the programs hash for the machine before the step. -/
def shownHash (view : View) : (status : Nat) → Option Commitment
  | 0 => view.commitment
  | 1 => some (stopped "Machine finished:" view.globalState)
  | 2 => some (stopped "Machine errored:" view.globalState)
  | _ => none

theorem shownHash_eq {view : View} {status : Nat} {whole : Commitment}
    (made : shownHash view status = some whole) : status ≤ 2 ∧ ∃ content, whole = .keccak content ∧
      content.bytes.length = hashedLength status := by
  unfold shownHash at made
  split at made
  · exact ⟨by decide, View.commitment_eq made⟩
  · cases made
    exact ⟨by decide, _, rfl, finished_length _ (length_word _)⟩
  · cases made
    exact ⟨by decide, _, rfl, errored_length _ (length_word _)⟩
  · cases made

/-- The status is that of the machine. -/
theorem status_eq {strings : Bytes → Prop} (apart : NoCollision strings) {machine : Machine}
    {view : View} {status : Nat} {whole : Commitment} (made : shownHash view status = some whole)
    (held : whole.Within strings) (within : machine.commitment.Within strings)
    (same : whole.bytes = machine.commitment.bytes) : status = statusOf machine := by
  obtain ⟨small, content, rfl, length⟩ := shownHash_eq made
  obtain ⟨content', eq, length'⟩ := machine_content machine
  rw [eq] at within same
  have := congrArg List.length (apart.open held within same)
  rw [length, length'] at this
  have small' : statusOf machine ≤ 2 := by
    cases machine <;> simp only [statusOf, Nat.zero_le, Nat.le_refl, Nat.reduceLeDiff]
  generalize statusOf machine = other at this small'
  rename' this => same
  rcases status with _ | _ | _ | _ <;> rcases other with _ | _ | _ | _ <;>
    first | rfl | exact absurd same (by decide) | omega

/-! ## A machine that has stopped -/

theorem stopped_globalState {strings : Bytes → Prop} (apart : NoCollision strings) {tag : String}
    {hash : Hash32} {state : GlobalState}
    (held : (stopped tag hash).Within strings)
    (within : (Commitment.keccak (tag ++ state.commitment)).Within strings)
    (same : (stopped tag hash).bytes = (Commitment.keccak (tag ++ state.commitment)).bytes) :
    hash.toBytes = state.commitment.bytes :=
  (append_split (apart.open held within same) rfl).2

/-- The view of zeros around the global state of a machine that has stopped. -/
def zeroView (globalState : Hash32) : View where
  values := ⟨[], 0⟩
  otherValues := ⟨0, 0⟩
  internal := ⟨[], 0⟩
  frames := ⟨none, 0⟩
  otherFrames := ⟨0, 0⟩
  globalState := globalState
  pc := ⟨0, 0, 0⟩
  recovery := 0
  modules := 0

theorem Reads.zeroView (state : GlobalState) :
    Reads Reading.view ((Commitment.raw (List.replicate 289 0)).bytes ++ state.commitment.bytes ++
      (Commitment.raw (List.replicate 76 0)).bytes) (Check.zeroView state.commitment.digest) := by
  have empty : Reads Reading.window (List.replicate 64 0) ⟨[], 0⟩ := by
    refine ((word 0).bind ((number (size := 32) (value := 0) (by decide)).bind
      ((counted 0).bind (.map (f := fun values => (⟨List.reverse values, 0⟩ : Window))
        (.pure []))))).cast ?_
    decide +kernel
  have others : Reads Reading.others (List.replicate 64 0) ⟨0, 0⟩ := by
    refine ((word 0).bind ((word 0).map (f := fun rest => (⟨0, rest⟩ : Others)))).cast ?_
    decide +kernel
  have frames : Reads Reading.frames (List.replicate 33 0) ⟨none, 0⟩ := by
    refine Reads.cast (part := Reading.frames) ((word 0).bind
      ((number (size := 1) (value := 0) (by decide)).bind (text' := [])
        (next := fun shown => if shown = 0 then Pure.pure (⟨none, 0⟩ : Frames) else do
          return (⟨some (← Reading.frame), 0⟩ : Frames)) (by
            rw [ite_eq_left rfl]
            exact .pure _))) ?_
    decide +kernel
  have hash := Reads.hash (commitment := state.commitment) (Commitment.length_keccak _)
  refine Reads.cast (part := Reading.view) (empty.bind (others.bind (empty.bind (frames.bind (others.bind (hash.bind
    ((index 0).bind ((index 0).bind ((index 0).bind ((word 0).bind ((word 0).map
      (f := fun modules => { Check.zeroView state.commitment.digest with modules })))))))))))) ?_
  have front : (List.replicate 64 0 ++ (List.replicate 64 0 ++ (List.replicate 64 0 ++
      (List.replicate 33 0 ++ (List.replicate 64 0)))) : Bytes) = List.replicate 289 0 := by
    decide +kernel
  have back : (Nitro.number 4 (0 : Index).toNat).bytes ++ ((Nitro.number 4 (0 : Index).toNat).bytes ++
      ((Nitro.number 4 (0 : Index).toNat).bytes ++ ((0 : Hash32).toBytes ++ (0 : Hash32).toBytes))) =
        List.replicate 76 0 := by decide +kernel
  rw [back, Commitment.bytes_raw, Commitment.bytes_raw, ← front]
  simp only [List.append_assoc]

/-- The programs start the program again as the rule does. -/
theorem startView_shows {setting : Setting} {globalState modules : Hash32} {state : GlobalState}
    (hash : globalState.toBytes = state.commitment.bytes)
    (root : modules.toBytes = (modulesRoot setting.program).bytes) :
    ∃ start, setting.start state = .running start ∧ (startView globalState modules).Shows start := by
  have zero : (0 : Hash32).toBytes = zeroHash.bytes := zeroHash_bytes.symm
  refine ⟨_, rfl, ?_⟩
  exact
    { thread := fun none => nomatch none
      main := fun none => nomatch none
      values := ⟨[.i32 0, .i32 0, .refNull], [], rfl, rfl, zero⟩
      otherValues := ⟨absentHash_bytes.symm, zero⟩
      internal := ⟨[], [], rfl, rfl, zero⟩
      frames := zero
      otherFrames := ⟨absentHash_bytes.symm, zero⟩
      globalState := hash
      pc := rfl
      recovery := rfl
      modules := root }

/-! ## All steps -/

theorem grows_running {step : Nat} {view : View} :
    Reading.Grows (Reading.running context step view) :=
  .ite .pure (.bind .require fun _ => .bind .module fun _ => .bind .openLeaf fun _ =>
    .bind .instruction fun _ => .bind .require fun _ => .execute)

theorem grows_halted {step : Nat} {finished : Bool} {globalState : Hash32} :
    Reading.Grows (Reading.halted context step finished globalState) :=
  .bind .globalState fun _ => .ite (.bind .orRefuse fun _ => .pure) .pure

/-- What comes after the hash of the machine before the step. -/
def afterwards (context : Context) (step : Nat) (view : View) : (status : Nat) → Reading Hash32
  | 0 => Reading.running context step view
  | 1 => Reading.halted context step true view.globalState
  | _ => Reading.halted context step false view.globalState

theorem grows_afterwards {step : Nat} {view : View} {status : Nat} :
    Reading.Grows (afterwards context step view status) := by
  unfold afterwards
  split
  · exact grows_running
  · exact grows_halted
  · exact grows_halted

theorem step_eq (step : Nat) (before : Hash32) : Reading.step context step before = (do
    let status ← Reading.number 1
    let view ← Reading.view
    Reading.compare (← Reading.orRefuse (shownHash view status)) before.toBytes
    afterwards context step view status) := by
  unfold Reading.step
  refine congrArg _ (funext fun status => congrArg _ (funext fun view => ?_))
  match status with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

/-- The programs return what the rule gives. -/
def Right (context : Context) (step : Nat) (supplies : Supply → Prop) (machine : Machine)
    (hash : Hash32) (_ : Proof) : Prop :=
  ∃ supply, supplies supply ∧ ∃ after, machine.next context.setting step supply = some after ∧
    hash.toBytes = after.commitment.bytes

theorem right_stopped {step : Nat} {supplies : Supply → Prop} {machine after : Machine}
    (given : ∃ supply, supplies supply)
    (rule : ∀ supply, machine.next context.setting step supply = some after) {hash : Hash32}
    {proof : Proof} (same : hash.toBytes = after.commitment.bytes) :
    Right context step supplies machine hash proof :=
  let ⟨supply, among⟩ := given
  ⟨supply, among, after, rule supply, same⟩

/-- The step of a machine that has stopped. -/
theorem gives_halted {step : Nat} (early : step ≤ lastStep) {supplies : Supply → Prop}
    (given : ∃ supply, supplies supply) (start : context.start.toBytes =
      (modulesRoot context.setting.program).bytes) {finished : Bool} {state : GlobalState}
    {machine : Machine} (kind : machine = if finished then .finished state else .errored state)
    (within : ¬ mode.honest → state.commitment.Within mode.strings)
    (within' : mode.honest → ∀ supply after, supplies supply →
      machine.next context.setting step supply = some after → after.commitment.Within mode.strings)
    {hash : Hash32} (same : hash.toBytes = state.commitment.bytes) {proof : Proof}
    (honest : mode.honest → proof.rest = state.encoding.bytes) :
    Gives mode (Right context step supplies machine)
      (Reading.halted context step finished hash proof) := by
  unfold Reading.halted
  refine (yields_gives.mp (yields_globalState (left := []) within same fun mine => by
    rw [honest mine, List.append_nil])).bind (fun shown proof' h => ?_) fun _ =>
      .ite (.bind .orRefuse fun _ => .pure) .pure
  obtain ⟨rfl, -⟩ := h
  by_cases again : finished ∧ step = 0 ∧
      shown.inboxPosition.toNat < context.setting.maxInboxMessagesRead.toNat
  · rw [ite_eq_left again]
    obtain ⟨rfl, rfl, more⟩ := again
    subst kind
    have rule : ∀ supply, (Machine.finished shown).next context.setting 0 supply =
        Option.some (context.setting.start shown) := fun supply => by
      unfold Machine.next
      rw [ite_eq_right (Nat.not_lt_of_le early)]
      exact ite_eq_left ⟨rfl, more⟩
    obtain ⟨running, eq, shows⟩ := startView_shows (setting := context.setting) same start
    have made := shows.gives (mode := mode) fun mine => by
      obtain ⟨supply, among⟩ := given
      rw [← eq]
      exact within' mine supply _ among (rule supply)
    cases whole : (startView hash context.start).commitment with
    | none =>
      rw [whole] at made
      exact made
    | some commitment =>
      rw [whole] at made
      refine fun _ => right_stopped given rule ?_
      rw [eq]
      exact (Commitment.toBytes_digest (made ▸ length_after (.running running))).trans made
  · rw [ite_eq_right again]
    refine fun _ => right_stopped (after := machine) given (fun supply => ?_) ?_
    · unfold Machine.next
      rw [ite_eq_right (Nat.not_lt_of_le early), kind]
      cases finished with
      | true => exact ite_eq_right fun h => again ⟨rfl, h⟩
      | false => rfl
    · refine (Commitment.toBytes_digest (Commitment.length_keccak _)).trans ?_
      rw [kind]
      cases finished <;> exact keccak_congr (append_congr rfl same)

end Blanc.Nitro.Check
