import Blanc.Nitro.Check.Count
import Blanc.Nitro.Check.Current
import Blanc.Nitro.Check.Step
import Blanc.Nitro.Check.Indirect
import Blanc.Nitro.Osp.Terms
import Blanc.Nitro.Wavm.WitnessSize

/-!
# The honest proof is short

What the check counts for the proof of an honest party. The bounds are those that the gas of the
native program is worked out from.
-/

namespace Blanc.Nitro.Check

open Jaune

/-- Two reads of one proof give the same. -/
theorem Reads.unique {α : Type} {part : Reading α} {text left : Bytes} {value a : α}
    {proof proof' : Proof} (reads : Reads part text value) (honest : proof.rest = text ++ left)
    (ran : part proof = some (a, proof')) : a = value ∧ proof'.rest = left := by
  obtain ⟨_, ran', rest⟩ := reads proof left honest
  cases ran.symm.trans ran'
  exact ⟨rfl, rest⟩

/-! ## Reads that hash no path -/

/-- From one proof to another `shown` values are counted, no path is hashed, and what is counted as
read is no longer there. -/
structure Proof.Plain (shown : Nat) (before after : Proof) : Prop where
  folds : after.folds = before.folds
  values : after.values = before.values + shown
  rest : after.taken + after.rest.length ≤ before.taken + before.rest.length
  questions : after.questions = before.questions

theorem Proof.Plain.trans {a b : Nat} {first second third : Proof} (h : first.Plain a second)
    (h' : second.Plain b third) : first.Plain (a + b) third :=
  ⟨h'.folds.trans h.folds, by rw [h'.values, h.values, Nat.add_assoc], h'.rest.trans h.rest,
    h'.questions.trans h.questions⟩

/-- A read that hashes no path and shows no value of the machine. -/
def Reading.Plain {α : Type} (part : Reading α) : Prop :=
  ∀ proof a proof', part proof = some (a, proof') → proof.Plain 0 proof'

namespace Reading.Plain

variable {α β : Type}

theorem pure {a : α} : Plain (pure a) := by
  rintro _ _ _ ⟨⟩
  exact ⟨rfl, rfl, Nat.le_refl _, rfl⟩

theorem bind {part : Reading α} {next : α → Reading β} (first : Plain part)
    (rest : ∀ a, Plain (next a)) : Plain (part >>= next) := by
  intro proof b proof' ran
  obtain ⟨⟨a, between⟩, one, two⟩ := Option.bind_eq_some_iff.mp ran
  exact (first _ _ _ one).trans (rest _ _ _ _ two)

theorem refuse : Plain (refuse : Reading α) := by rintro _ _ _ ⟨⟩

theorem require {holds : Prop} [Decidable holds] : Plain (require holds) := by
  unfold Reading.require
  split
  · exact pure
  · exact refuse

theorem orRefuse {x : Option α} : Plain (orRefuse x) := by
  cases x with
  | none => exact refuse
  | some _ => exact pure

theorem take {size : Nat} : Plain (take size) := by
  intro proof _ _ ran
  unfold Reading.take at ran
  split at ran
  · rename_i enough
    cases ran
    exact ⟨rfl, rfl, by dsimp only; rw [List.length_drop]; omega, rfl⟩
  · cases ran

theorem number {size : Nat} : Plain (number size) := take.bind fun _ => pure
theorem word : Plain word := take.bind fun _ => pure
theorem index : Plain index := number.bind fun _ => pure

theorem many {item : Reading α} (one : Plain item) : ∀ count, Plain (many item count)
  | 0 => pure
  | count + 1 => one.bind fun _ => (many one count).bind fun _ => pure

theorem compare {shown : Commitment} {expected : Bytes} : Plain (compare shown expected) :=
  require.bind fun _ => by
    rintro _ _ _ ⟨⟩
    exact ⟨rfl, rfl, Nat.le_refl _, rfl⟩

theorem path : Plain path := number.bind fun count => many word count

theorem value : Plain value := number.bind fun _ => require.bind fun _ => word.bind fun _ => pure

theorem others : Plain others := word.bind fun _ => word.bind fun _ => pure

theorem frame : Plain frame := value.bind fun _ => word.bind fun _ => index.bind fun _ =>
  index.bind fun _ => pure

theorem frames : Plain frames := word.bind fun _ => number.bind fun _ => by
  split
  · exact pure
  · exact frame.bind fun _ => pure

theorem module : Plain module := word.bind fun _ => number.bind fun _ => number.bind fun _ =>
  word.bind fun _ => word.bind fun _ => word.bind fun _ => word.bind fun _ => index.bind fun _ =>
    pure

theorem instructions : Plain instructions := number.bind fun count =>
  many (number.bind fun _ => word.bind fun _ => pure) count

end Reading.Plain

theorem many_length {α : Type} {item : Reading α} : ∀ {count : Nat} {proof proof' : Proof}
    {items : List α}, Reading.many item count proof = some (items, proof') → items.length = count
  | 0, _, _, _, ran => by
    cases ran
    rfl
  | count + 1, _, _, _, ran => by
    obtain ⟨⟨_, _⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_, _⟩, more, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    exact congrArg (· + 1) (many_length more)

theorem window_counts {proof proof' : Proof} {window : Window}
    (ran : Reading.window proof = some (window, proof')) :
    proof.Plain window.shown.length proof' := by
  obtain ⟨⟨_, _⟩, one, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨count, between⟩, two, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨items, _⟩, four, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  have shown : between.Plain count { between with values := between.values + count } :=
    ⟨rfl, rfl, Nat.le_refl _, rfl⟩
  have all := (((Reading.Plain.word _ _ _ one).trans (Reading.Plain.number _ _ _ two)).trans
    shown).trans (Reading.Plain.many .value _ _ _ _ four)
  dsimp only
  rw [List.length_reverse, many_length four]
  rwa [Nat.add_zero, Nat.zero_add] at all

/-- The view of a machine: only the values that it shows are counted. -/
theorem view_counts {proof proof' : Proof} {view : View}
    (ran : Reading.view proof = some (view, proof')) :
    proof.Plain (view.values.shown.length + view.internal.shown.length) proof' := by
  obtain ⟨⟨values, _⟩, one, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _⟩, two, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨internal, _⟩, three, ran⟩ := Option.bind_eq_some_iff.mp ran
  have before := ((window_counts one).trans (Reading.Plain.others _ _ _ two)).trans
    (window_counts three)
  obtain ⟨⟨_, _⟩, a1, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _⟩, a2, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _⟩, a3, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _⟩, a4, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _⟩, a5, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _⟩, a6, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _⟩, a7, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _⟩, a8, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  exact (((((((before.trans (Reading.Plain.frames _ _ _ a1)).trans
    (Reading.Plain.others _ _ _ a2)).trans (Reading.Plain.word _ _ _ a3)).trans
    (Reading.Plain.index _ _ _ a4)).trans (Reading.Plain.index _ _ _ a5)).trans
    (Reading.Plain.index _ _ _ a6)).trans (Reading.Plain.word _ _ _ a7)).trans
    (Reading.Plain.word _ _ _ a8)

theorem require_eq {holds : Prop} [Decidable holds] {proof proof' : Proof}
    (ran : Reading.require holds proof = some ((), proof')) : proof' = proof := by
  unfold Reading.require at ran
  split at ran <;> cases ran
  rfl

theorem compare_rest {shown : Commitment} {expected : Bytes} {proof proof' : Proof}
    (ran : Reading.compare shown expected proof = some ((), proof')) :
    proof'.rest = proof.rest := by
  obtain ⟨⟨_, _⟩, required, noted⟩ := Option.bind_eq_some_iff.mp ran
  cases noted
  rw [require_eq required]

/-- The status and the view, if the honest proof shows this view. -/
theorem opening_counts {before : Hash32} {read : Bytes} {proof' : Proof} {r : Nat × View}
    {status : Nat} (small : status < 256 ^ 1) {text left : Bytes} {view : View}
    (reads : Reads Reading.view text view)
    (honest : read = (number 1 status).bytes ++ (text ++ left))
    (ran : opening before { rest := read } = some (r, proof')) :
    r = (status, view) ∧ proof'.rest = left ∧ ({ rest := read } : Proof).Plain
      (view.values.shown.length + view.internal.shown.length) proof' := by
  obtain ⟨⟨_, proof1⟩, one, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨rfl, rest1⟩ := (Reads.number (size := 1) small).unique (proof := { rest := read })
    honest one
  obtain ⟨⟨_, proof2⟩, two, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨rfl, rest2⟩ := reads.unique rest1 two
  obtain ⟨⟨_, proof3⟩, three, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, proof4⟩, four, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  obtain ⟨-, rfl⟩ := orRefuse_eq three
  have all := ((Reading.Plain.number _ _ _ one).trans (view_counts two)).trans
    (Reading.Plain.compare _ _ _ four)
  rw [Nat.zero_add, Nat.add_zero] at all
  exact ⟨rfl, (compare_rest four).trans rest2, all⟩

/-! ## The module and the instruction -/

/-- A path is hashed once where it is read. -/
theorem openLeaf_counts {tag : String} {index : Nat} {leaf : Commitment} {root : Hash32}
    {proof proof' : Proof} {path : List Hash32}
    (ran : openLeaf tag index leaf root proof = some (path, proof')) :
    proof'.folds = proof.folds + path.length ∧ proof'.values = proof.values := by
  obtain ⟨⟨shown, _⟩, one, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _⟩, two, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _⟩, four, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  obtain ⟨-, rfl⟩ := orRefuse_eq two
  have h := Reading.Plain.path _ _ _ one
  have h' := Reading.Plain.compare _ _ _ four
  exact ⟨h'.folds.trans (congrArg (· + path.length) h.folds), h'.values.trans h.values⟩

theorem module_counts {proof proof' : Proof} {index : Nat} {root : Hash32}
    {r : ModuleView × List Hash32} (ran : (do
      let module ← Reading.module
      let path ← openLeaf "Module merkle tree:" index module.commitment root
      return (module, path) : Reading _) proof = some (r, proof')) :
    proof'.folds = proof.folds + r.2.length ∧ proof'.values = proof.values := by
  obtain ⟨⟨_, _⟩, one, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _⟩, two, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  have h := Reading.Plain.module _ _ _ one
  have h' := openLeaf_counts two
  exact ⟨h'.1.trans (congrArg (· + _) h.folds), h'.2.trans h.values⟩

/-- The paths to the instruction of an honest proof have at most 64 layers together. -/
theorem instruction_counts {pc : ProgramCounter} {root : Hash32} {proof proof' : Proof}
    {module : Module} {code : Function} {raw : RawInstruction} {left : Bytes}
    (here : module.functions[pc.function.toNat]? = some code) (fits : module.IndicesFit)
    (honest : proof.rest = (shownInstruction pc module).bytes ++ left)
    (ran : Reading.instruction pc root proof = some (raw, proof')) (after : proof'.rest = left) :
    proof'.folds ≤ proof.folds + 64 ∧ proof.taken ≤ proof'.taken := by
  have counted := Reading.Costs.instruction (quiet := True) _ _ _ ran
  obtain ⟨⟨_, proof1⟩, one, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨path1, proof2⟩, two, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨path2, proof3⟩, three, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _⟩, four, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, kept⟩, five, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, proof4⟩, seven, end'⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨-, rfl⟩ := orRefuse_eq end'
  obtain ⟨-, rfl⟩ := orRefuse_eq five
  obtain ⟨-, rfl⟩ := orRefuse_eq four
  -- What is left after the instructions are the two paths.
  have codeHere : (module.functions[pc.function.toNat]?).getD [] = code := by rw [here]; rfl
  have text : (shownInstruction pc module).bytes = (code.chunk (pc.instruction.toNat / chunkSize)).bytes ++
      (listProof "Instruction merkle tree:" code.chunks (pc.instruction.toNat / chunkSize) ++
        listProof "Function merkle tree:" (module.functions.map Function.commitment)
          pc.function.toNat).bytes := by
    unfold shownInstruction
    dsimp only
    rw [codeHere]
    simp only [Commitment.bytes_append, List.append_assoc]
  rw [text, List.append_assoc] at honest
  obtain ⟨-, rest1⟩ := (reads_instructions (code := chunkOf code (pc.instruction.toNat / chunkSize))
    (Nat.lt_of_le_of_lt (chunkOf_length _ _) (by decide))).unique honest one
  have short : (listProof "Instruction merkle tree:" code.chunks (pc.instruction.toNat / chunkSize) ++
        listProof "Function merkle tree:" (module.functions.map Function.commitment)
          pc.function.toNat).size ≤ 2050 := by
    have length := fits.instructionCount _ (List.mem_of_getElem? here)
    have one := size_listProof (tag := "Instruction merkle tree:") (leaves := code.chunks)
      (length_map_commitment fun _ => Commitment.length_keccak _) (h := 32) (by
        unfold Function.chunks chunkSize
        rw [List.length_map, List.length_range]
        omega) (pc.instruction.toNat / chunkSize)
    have two := size_listProof (tag := "Function merkle tree:")
      (leaves := module.functions.map Function.commitment)
      (length_map_commitment fun _ => Commitment.length_keccak _)
      (h := 32) (by rw [List.length_map]; exact fits.functionCount.le) pc.function.toNat
    rw [Commitment.size_append]
    omega
  have total := congrArg List.length rest1
  rw [List.length_append] at total
  have h1 := Reading.Plain.instructions _ _ _ one
  have h2 := Reading.Plain.path _ _ _ two
  have h3 := Reading.Plain.path _ _ _ three
  have h4 := Reading.Plain.compare _ _ _ seven
  have c1 := Reading.Costs.instructions (quiet := True) _ _ _ one
  have c2 := Reading.Costs.path (quiet := True) _ _ _ two
  have c3 := Reading.Costs.path (quiet := True) _ _ _ three
  have c4 := Reading.Costs.compare (quiet := True) _ _ _ seven
  have e1 := h1.folds
  have e2 := h2.folds
  have e3 := h3.folds
  have e4 : proof'.folds = kept.folds + (path1.length + path2.length) := h4.folds
  have f1 := c1.folds
  have f2 := c2.folds
  have f3 := c3.folds
  have f4 : 16 * proof'.folds + 0 + kept.taken ≤
    16 * (kept.folds + (path1.length + path2.length)) + proof'.taken + 0 := c4.folds
  have r2 := h2.rest
  have r3 := h3.rest
  have r4 : proof'.taken + proof'.rest.length ≤ kept.taken + kept.rest.length := h4.rest
  have last := congrArg List.length after
  change (Commitment.bytes _).length ≤ _ at short
  dsimp only at *
  omega

/-! ## The instruction itself -/

variable {mode : Mode} {context : Context} {supply : Supply} {extra : Bytes} {state : Running}
  {module : Module} {code : Function} {instruction : Instruction} {step : Nat}

/-- What is needed of an instruction beyond its result: an honest proof has little for it besides
the content of a preimage or a message, and the Bridge is only asked about the supply. -/
def Frugal (mode : Mode) (context : Context) (supply : Supply) (extra : Bytes) (state : Running)
    (instruction : Instruction) : Prop :=
  ∀ known shown answer shown', operation instruction.opcode = some known →
    Popped mode state extra 0 shown state →
      (known.run context instruction.argument.digest).run.run shown = some (answer, shown') →
        shown'.proof.taken ≤ shown.proof.taken + 3131 ∧
          ∀ question ∈ shown'.proof.questions, question ∈ shown.proof.questions ∨
            supply.AsksAbout question.1 question.2.toNat

/-- This is so of every instruction that shows no preimage and no message. -/
theorem frugal_quiet (mine : mode.honest) (short : extra.length ≤ 3131)
    (still : operation instruction.opcode ≠ some .read_inbox_message) :
    Frugal mode context supply extra state instruction := by
  intro known shown answer shown' opcode start ran
  obtain ⟨-, spent⟩ := Run.Costs.run (quiet := True) known
    (fun _ eq => still (eq ▸ opcode)) _ _ _ rfl ran
  have rest := spent.rest
  rw [start.extra mine] at rest
  refine ⟨by omega, fun question mem => .inl ?_⟩
  rwa [spent.questions trivial] at mem

/-- What the whole check counts for an honest proof. -/
structure Proof.Short (supply : Supply) (proof : Proof) : Prop where
  taken : proof.taken ≤ 9200
  folds : proof.folds ≤ 330
  values : proof.values ≤ 4
  questions : ∀ question ∈ proof.questions, supply.AsksAbout question.1 question.2.toNat

theorem costs_halted {quiet : Prop} {finished : Bool} {globalState : Hash32} :
    Reading.Costs quiet 0 (fun _ => 0) (Reading.halted context step finished globalState) :=
  Reading.Costs.globalState.next fun _ => .ite (Reading.Costs.orRefuse.next fun _ =>
    .pure (Nat.le_refl _)) (.pure (Nat.le_refl _))

theorem short_stopped {finished : Bool} {state : GlobalState} {machine : Machine}
    (kind : machine = if finished then .finished state else .errored state) {before hash : Hash32}
    {proof' : Proof} (ran : Reading.step context step before
      { rest := (shownStopped (statusOf machine) state).bytes } = some (hash, proof')) :
    proof'.Short supply := by
  have small : statusOf machine < 256 ^ 1 := by
    rw [kind]
    cases finished
    · exact (by decide : 2 < 256 ^ 1)
    · exact (by decide : 1 < 256 ^ 1)
  have total : (shownStopped (statusOf machine) state).bytes.length ≤ 9200 := by
    have := Machine.witness_length_le (step := 0) (supply := .nothing) (blobProof := [])
      (machine := machine) (by rw [kind]; cases finished <;> exact trivial)
      (by rw [kind]; cases finished <;> exact trivial) (by decide)
    rw [show Supply.nothing.size = 0 from rfl, Nat.add_zero] at this
    rw [kind] at this ⊢
    cases finished
    · exact this
    · exact this
  generalize whole : (shownStopped (statusOf machine) state).bytes = read at ran total
  rw [step_opening] at ran
  obtain ⟨⟨r, proof1⟩, one, two⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨rfl, rest, plain⟩ := opening_counts (left := state.encoding.bytes) small
    (Reads.zeroView state) (by
      rw [← whole]
      unfold shownStopped
      simp only [Commitment.bytes_append, List.append_assoc]) one
  have eq : afterwards context step (zeroView state.commitment.digest) (statusOf machine) =
      Reading.halted context step finished state.commitment.digest := by
    rw [kind]
    cases finished <;> rfl
  dsimp only at two
  rw [eq] at two
  have spent := costs_halted (quiet := True) _ _ _ two
  have length : state.encoding.bytes.length = 80 := GlobalState.size_encoding state
  have folds := plain.folds
  have values := plain.values
  have eaten := plain.rest
  have folds' := spent.folds
  have eaten' := spent.rest
  rw [rest, length] at eaten eaten'
  dsimp only [zeroView, List.length_nil] at folds values eaten folds' eaten'
  refine ⟨by omega, by omega, by rw [spent.values, values]; decide, fun question mem => ?_⟩
  rw [spent.questions trivial, plain.questions] at mem
  cases mem

/-- What is left of the proof is what the instruction leaves. -/
theorem execute_left {raw : RawInstruction} {view : View} {shown : ModuleView} {path : List Hash32}
    {proof proof' : Proof} {hash : Hash32}
    (ran : Reading.execute context raw view shown path proof = some (hash, proof')) :
    ∃ known answer left, operation raw.opcode = some known ∧
      (known.run context raw.argument).run.run { view, module := shown, modulePath := path, proof } =
        some (answer, left) ∧ left.proof = proof' := by
  unfold Reading.execute at ran
  cases opcode : operation raw.opcode with
  | none =>
    rw [opcode] at ran
    cases ran
  | some known =>
    rw [opcode] at ran
    change Option.bind ((known.run context raw.argument).run.run _) _ = _ at ran
    obtain ⟨⟨answer, left⟩, one, ran⟩ := Option.bind_eq_some_iff.mp ran
    refine ⟨known, answer, left, rfl, one, ?_⟩
    have finish : ∀ {made : Option Commitment}, (made.bind fun whole =>
        some (whole.digest, left.proof)) = some (hash, proof') → left.proof = proof' := by
      intro made same
      cases made <;> cases same
      rfl
    cases answer with
    | ok _ => exact finish (made := left.view.commitment) ran
    | error halt =>
      cases halt with
      | finish =>
        exact finish (made := some (stopped "Machine finished:" left.view.globalState)) ran
      | failure => exact finish (made := left.view.afterFailure) ran

/-- The step of a running machine. -/
theorem short_running (mine : mode.honest) (thread : state.recovery.isSome → state.cothreads ≠ [])
    (wellFormed : (Machine.running state).WellFormed)
    (indices : (Machine.running state).IndicesFit)
    (within : (Machine.running state).commitment.Within mode.strings)
    (present : StacksPresent (.running state))
    (parts : step ≠ lastStep → state.modules[state.pc.module.toNat]? = some module ∧
      module.functions[state.pc.function.toNat]? = some code ∧
      code[state.pc.instruction.toNat]? = some instruction ∧
      Frugal mode context supply extra (advanced state) instruction)
    {before hash : Hash32} (same : before.toBytes = (Machine.running state).commitment.bytes)
    {read : Bytes} (honest : read = state.shown.bytes ++
      if step = lastStep then [] else shownStep state module extra) {proof' : Proof}
    (ran : Reading.step context step before { rest := read } = some (hash, proof')) :
    proof'.Short supply := by
  rw [step_opening] at ran
  obtain ⟨⟨r, proof1⟩, one, two⟩ := Option.bind_eq_some_iff.mp ran
  have opened := gives_opening_running (mode := mode) thread within (fun _ => present) same
    (proof := { rest := read }) fun _ => honest
  rw [one] at opened
  obtain ⟨⟨-, opened⟩, -⟩ := opened fun no => absurd mine no
  obtain ⟨rfl, rest1, plain⟩ := opening_counts (status := 0)
    (left := if step = lastStep then [] else shownStep state module extra) (by decide)
    (Reads.view (state := state))
    (honest.trans (by
      unfold Running.shown
      simp only [Commitment.bytes_append, List.append_assoc])) one
  have most : proof1.values ≤ 4 := by
    rw [plain.values]
    dsimp only [honestView, honestWindow]
    rw [List.length_map, List.length_map, List.length_take, List.length_take]
    omega
  have shownLength : state.shown.bytes.length ≤ 603 := state.size_shown
  have eaten := plain.rest
  dsimp only at eaten opened two
  rw [rest1, honest, List.length_append] at eaten
  have folds1 := plain.folds
  dsimp only at folds1
  change Reading.running context step (honestView state) proof1 = _ at two
  unfold Reading.running at two
  by_cases last : step = lastStep
  · rw [ite_eq_left last] at two
    cases two
    refine ⟨by omega, by omega, most, fun question mem => ?_⟩
    rw [plain.questions] at mem
    cases mem
  rw [ite_eq_right last] at two
  obtain ⟨moduleHere, codeHere, next, frugal⟩ := parts last
  have good := wellFormed _ (List.mem_of_getElem? moduleHere)
  have fits := indices.1.2 _ (List.mem_of_getElem? moduleHere)
  rw [ite_eq_right last] at eaten rest1
  obtain ⟨⟨_, _⟩, bounded, two⟩ := Option.bind_eq_some_iff.mp two
  cases require_eq bounded
  obtain ⟨⟨shown, proof2⟩, a1, two⟩ := Option.bind_eq_some_iff.mp two
  obtain ⟨⟨path, proof3⟩, a2, two⟩ := Option.bind_eq_some_iff.mp two
  have a : (do
      let module ← Reading.module
      let path ← openLeaf "Module merkle tree:" state.pc.module.toNat module.commitment
        (honestView state).modules
      return (module, path) : Reading _) proof1 = some ((shown, path), proof3) :=
    Option.bind_eq_some_iff.mpr ⟨_, a1, Option.bind_eq_some_iff.mpr ⟨_, a2, rfl⟩⟩
  have got := gives_module (mode := mode) within.content.right.right opened.shows.modules moduleHere
    (Nat.lt_of_le_of_lt (length_le_of_wellFormed good.memory) (by decide))
    (fun _ => indices.1.1) (proof := proof1) fun _ => rest1
  rw [a] at got
  obtain ⟨shows, path_eq, rest3⟩ := got fun no => absurd mine no
  dsimp only at shows path_eq rest3
  have rest3 := rest3 mine
  obtain ⟨folds3, -⟩ := module_counts a
  dsimp only at folds3
  have layers : path.length ≤ 32 := by
    rw [path_eq, length_beside]
    exact Nat.clog_le_of_le_pow indices.1.1
  have spent3 := (Reading.Costs.module (quiet := True) _ _ _ a1).trans
    (Reading.Costs.openLeaf' (quiet := True) _ _ _ a2)
  obtain ⟨⟨raw, proof4⟩, b, two⟩ := Option.bind_eq_some_iff.mp two
  have got := gives_instruction (mode := mode)
    ((item_within within.content.right.right (item := module.commitment) (by
      rw [List.getElem?_map, moduleHere]
      rfl)).content.right.left.left.right) shows.functions codeHere next
    (fun _ => ⟨fits.functionCount, fits.instructionCount _ (List.mem_of_getElem? codeHere)⟩)
    (proof := proof3) fun _ => rest3
  rw [show Reading.instruction state.pc shown.functions proof3 = _ from b] at got
  obtain ⟨rfl, rest4⟩ := got fun no => absurd mine no
  have rest4 := rest4 mine
  have few := instruction_counts codeHere fits rest3 b rest4
  have spent4 := Reading.Costs.instruction (quiet := True) _ _ _ b
  obtain ⟨⟨_, _⟩, bounded, two⟩ := Option.bind_eq_some_iff.mp two
  cases require_eq bounded
  obtain ⟨known, answer, left, opcode, b2, rfl⟩ := execute_left two
  have start : Popped mode (advanced state) extra 0
      { view := { honestView state with pc := { (honestView state).pc with
          instruction := (honestView state).pc.instruction + 1 } },
        module := shown, modulePath := path, proof := proof4 } (advanced state) :=
    { stands := ⟨opened.shows.advanced, module, moduleHere, shows, path_eq⟩
      state := (popped_zero (state := advanced state) opened.shows.thread).symm
      enough := fun honest => (opened.enough honest).trans_eq (Nat.zero_add _).symm
      frame := opened.frame
      internal := opened.internal
      extra := fun _ => rest4 }
  obtain ⟨-, spent⟩ := Run.Costs.run (quiet := False) known (fun no => no.elim) _ _ _ rfl b2
  obtain ⟨little, asked⟩ := frugal known _ _ _ opcode start b2
  have folds5 := spent.folds
  have kept : keptAfter (fun _ : Unit => 0) answer = 0 := by cases answer <;> rfl
  rw [kept] at folds5
  have c3 := spent3.rest
  have c4 := spent4.rest
  have moduleLength : (shownModule state.modules state.pc.module.toNat module).bytes.length ≤ 1205 :=
    size_shownModule indices.1.1 _ _
  have instructionLength : (shownInstruction state.pc module).bytes.length ≤ 4227 :=
    size_shownInstruction fits _
  rw [rest1, rest3] at c3
  rw [rest3, rest4] at c4
  unfold shownStep at c3 eaten
  simp only [List.length_append] at c3 c4 eaten
  dsimp only at folds5 little c3 c4 few
  refine ⟨by omega, by omega, ?_, fun question mem => ?_⟩
  · rw [spent.values]
    exact (spent4.values.trans spent3.values).trans_le most
  · rcases asked question mem with old | asks
    · have old : question ∈ proof4.questions := old
      rw [spent4.questions trivial, spent3.questions trivial, plain.questions] at old
      cases old
    · exact asks

end Blanc.Nitro.Check
