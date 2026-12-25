import Blanc.Nitro.Check.Cothreads
import Blanc.Nitro.Check.Control
import Blanc.Nitro.Check.GlobalState
import Blanc.Nitro.Check.Indirect
import Blanc.Nitro.Check.Modules
import Blanc.Nitro.Check.Numbers
import Blanc.Nitro.Check.Eaten
import Blanc.Nitro.Osp.Outside
import Blanc.Nitro.Osp.Reduction

/-!
# The check is right, and it accepts an honest proof

`isSound` and `isComplete` prove the two statements about the model that
`Blanc.Nitro.Osp.Reduction` asks for.
-/

namespace Blanc.Nitro.Check

open Jaune Blanc.Chain

/-! ## The supply -/

/-- The supplies for which the rule is followed: the one that is given if the proof is honest, and
otherwise one that differs from it only in the bytes that no program checks. -/
def Supplied (mode : Mode) (supply other : Supply) : Prop :=
  (mode.honest → other = supply) ∧ (¬ mode.honest → SameSupply supply other)

theorem Supplied.exists (mode : Mode) (supply : Supply) : ∃ other, Supplied mode supply other := by
  by_cases mine : mode.honest
  · exact ⟨supply, fun _ => rfl, fun no => absurd mine no⟩
  · obtain ⟨other, same⟩ := SameSupply.exists supply
    exact ⟨other, fun yes => absurd yes mine, fun _ => same⟩

theorem SameSupply.withSenderPadding {supply other : Supply} (same : SameSupply supply other) :
    ∃ padding, other = supply.withSenderPadding padding := by
  cases supply with
  | message inbox index content =>
    obtain ⟨bytes, rfl, same⟩ := same
    cases inbox with
    | sequencer =>
      cases same
      exact ⟨Vector.replicate 12 0, rfl⟩
    | delayed =>
      obtain ⟨padding, rfl⟩ := same
      exact ⟨padding, rfl⟩
  | _ =>
    cases same
    exact ⟨Vector.replicate 12 0, rfl⟩

/-- Only a read of a message depends on these bytes. -/
theorem execute_same {setting : Setting} {supply other : Supply} (same : SameSupply supply other)
    {instruction : Instruction} (none : ∀ inbox, instruction ≠ .read_inbox_message inbox) :
    instruction.execute setting other = instruction.execute setting supply := by
  cases supply with
  | message inbox index content =>
    obtain ⟨bytes, rfl, -⟩ := same
    cases instruction with
    | read_inbox_message inbox => exact absurd rfl (none inbox)
    | _ => rfl
  | _ =>
    cases same
    rfl

variable {mode : Mode} {context : Context} {supply : Supply} {blobProof : Bytes} {state : Running}
  {module : Module} {code : Function} {instruction : Instruction} {step : Nat}

theorem Carried.among {result : Except Halt Unit} {after : Running}
    (h : Carried mode context supply blobProof state module instruction)
    (none : ∀ inbox, instruction ≠ .read_inbox_message inbox)
    (ran : (instruction.execute context.setting supply).run.run state = some (result, after)) :
    CarriedBy mode context (Supplied mode supply)
      (instruction.shown state module supply blobProof).bytes state instruction := by
  obtain ⟨known, opcode, h⟩ := h
  refine ⟨known, opcode, fun shown start => ?_⟩
  have h := h shown state start result after ran
  revert h
  cases (known.run context instruction.argument.digest).run.run shown with
  | none => exact id
  | some _ =>
    intro h fair
    obtain ⟨other, among⟩ := Supplied.exists mode supply
    refine ⟨other, among, result, after, ?_, h fair⟩
    by_cases mine : mode.honest
    · rw [among.1 mine]
      exact ran
    · rw [execute_same (among.2 mine) none]
      exact ran

/-! ## Every instruction -/

theorem carriedBy (standing : Standing mode state)
    (mainPresent : Present state.main) (waiting : Waiting mode.honest state instruction)
    (here : state.modules[state.pc.module.toNat]? = some module)
    (inModule : code ∈ module.functions) (inCode : instruction ∈ code)
    (known : ¬ mode.honest → (supply.commitment context.setting).Within mode.supplied)
    (sha256 : ∀ content, supply = .preimage content → ∀ input, mode.sha256 input →
      Bytes.sha256 input = Bytes.sha256 content → input = content)
    (points : ∀ input, mode.points input → ∀ index < 4096,
      input.extract 32 64 = (pointOf (32 * index)).toU256.toBytes →
      input.extract 64 96 = (context.setting.blob (Bytes.toU256 (input.take 32))).extract
        (32 * index) (32 * index + 32))
    (provable : mode.honest → ∀ kind, instruction = .read_preimage kind →
      ∀ content, supply = .preimage content → integerAt state.active.values 0 % 32 = 0 →
      ∀ hash, module.memory.readWord (integerAt state.active.values 1) = some hash →
        PreimageKind.Provable blobProof hash content (integerAt state.active.values 0) kind)
    {result : Except Halt Unit} {after : Running}
    (ran : (instruction.execute context.setting supply).run.run state = some (result, after)) :
    CarriedBy mode context (Supplied mode supply)
      (instruction.shown state module supply blobProof).bytes state instruction := by
  cases instruction
  case read_inbox_message inbox => exact Carried.read_inbox_message standing here known ran
  all_goals refine Carried.among ?_ (by rintro _ ⟨⟩) ran
  case unreachable => exact Carried.unreachable
  case nop => exact Carried.nop
  case «return» => exact Carried.return_
  case call => exact Carried.call here _
  case call_indirect => exact Carried.call_indirect standing here inModule inCode
  case local_get => exact Carried.local_get standing _
  case local_set => exact Carried.local_set standing _
  case global_get => exact Carried.global_get standing here _
  case global_set => exact Carried.global_set standing here _
  case load => exact Carried.load standing here _ _
  case store => exact Carried.store standing here _ _
  case memory_size => exact Carried.memory_size standing here
  case memory_grow => exact Carried.memory_grow standing here
  case drop => exact Carried.drop
  case select => exact Carried.select
  case i32_const => exact Carried.i32_const _
  case i64_const => exact Carried.i64_const _
  case f32_const => exact Carried.f32_const _
  case f64_const => exact Carried.f64_const _
  case eqz => exact Carried.eqz _
  case compare => exact Carried.compare _ _
  case count => exact Carried.count _ _
  case compute => exact Carried.compute _ _
  case convert => exact Carried.convert _
  case init_frame => exact Carried.init_frame _
  case jump => exact Carried.jump here _
  case jump_if => exact Carried.jump_if here _
  case move_to_internal => exact Carried.move_to_internal
  case move_from_internal => exact Carried.move_from_internal
  case dup => exact Carried.dup
  case cross_module_call => exact Carried.cross_module_call here _ _
  case cross_module_forward => exact Carried.cross_module_forward here _ _
  case cross_module_internal_call => exact Carried.cross_module_internal_call standing here _
  case caller_module_internal_call => exact Carried.caller_module_internal_call here _
  case get_global_state_bytes32 => exact Carried.get_global_state_bytes32 standing here
  case set_global_state_bytes32 => exact Carried.set_global_state_bytes32 standing here
  case get_global_state_u64 => exact Carried.get_global_state_u64 standing
  case set_global_state_u64 => exact Carried.set_global_state_u64 standing
  case read_preimage =>
    exact Carried.read_preimage standing here known sha256 points fun mine => provable mine _ rfl
  case halt_and_set_finished => exact Carried.halt_and_set_finished
  case link_module => exact Carried.link_module standing here
  case unlink_module => exact Carried.unlink_module standing
  case new_cothread => exact Carried.new_cothread standing waiting
  case pop_cothread => exact Carried.pop_cothread standing waiting
  case switch_thread => exact Carried.switch_thread standing _ mainPresent waiting

/-! ## Every machine -/

/-- The instruction that runs shows the same after the program counter has moved. -/
theorem shown_advanced :
    instruction.shown (advanced state) module supply blobProof =
      instruction.shown state module supply blobProof := by
  cases instruction <;> rfl

theorem instruction_here (here : state.modules[state.pc.module.toNat]? = some module)
    (codeHere : module.functions[state.pc.function.toNat]? = some code)
    (next : code[state.pc.instruction.toNat]? = some instruction) :
    state.instruction = some instruction := by
  unfold Running.instruction
  rw [here]
  change (module.functions[state.pc.function.toNat]?).bind _ = _
  rw [codeHere]
  exact next

theorem witness_running (here : state.modules[state.pc.module.toNat]? = some module)
    (codeHere : module.functions[state.pc.function.toNat]? = some code)
    (next : code[state.pc.instruction.toNat]? = some instruction) (early : step ≠ lastStep) :
    ((Machine.running state).witness step supply blobProof).bytes = state.shown.bytes ++
      shownStep state module (instruction.shown (advanced state) module supply blobProof).bytes := by
  unfold Machine.witness
  dsimp only
  rw [here, instruction_here here codeHere next]
  dsimp only
  rw [ite_eq_right early, shown_advanced]
  unfold shownStep
  simp only [Commitment.bytes_append, List.append_assoc]

theorem witness_last :
    ((Machine.running state).witness lastStep supply blobProof).bytes = state.shown.bytes := by
  unfold Machine.witness
  dsimp only
  split
  · rw [ite_eq_left rfl, Commitment.bytes_append]
    exact List.append_nil _
  · rfl

/-- The check follows the rule, for either kind of proof. -/
theorem gives_step {machine : Machine}
    (start : context.start = (modulesRoot context.setting.program).digest)
    (defined : (machine.next context.setting step supply).isSome) (wellFormed : machine.WellFormed)
    (indices : mode.honest → machine.IndicesFit) (own : machine.commitment.Within mode.own)
    (waiting : WaitingPresent mode.honest step machine)
    (present : mode.honest → StacksPresent machine)
    (present' : mode.honest → ∀ after, machine.next context.setting step supply = some after →
      StacksPresent after)
    (known : ¬ mode.honest → (supply.commitment context.setting).Within mode.supplied)
    (sha256 : ∀ content, supply = .preimage content → ∀ input, mode.sha256 input →
      Bytes.sha256 input = Bytes.sha256 content → input = content)
    (points : ∀ input, mode.points input → ∀ index < 4096,
      input.extract 32 64 = (pointOf (32 * index)).toU256.toBytes →
      input.extract 64 96 = (context.setting.blob (Bytes.toU256 (input.take 32))).extract
        (32 * index) (32 * index + 32))
    (provable : mode.honest → machine.PreimageIsProvable step supply blobProof) {proof : Proof}
    (honest : mode.honest → proof.rest = (machine.witness step supply blobProof).bytes) :
    Gives mode (Right context step (Supplied mode supply) machine)
      (Reading.step context step machine.commitment.digest proof) := by
  obtain ⟨after, rule⟩ := Option.isSome_iff_exists.mp defined
  have early := next_step_le rule
  have within : machine.commitment.Within mode.strings := fun _ h => mode.own_le _ (own _ h)
  have present' : mode.honest → ∀ other after, Supplied mode supply other →
      machine.next context.setting step other = some after →
        StacksPresent after := fun mine other after among rule =>
    present' mine after (among.1 mine ▸ rule)
  have start : context.start.toBytes = (modulesRoot context.setting.program).bytes := by
    rw [start]
    exact Commitment.toBytes_digest (length_merkleRoot
      (length_map_commitment fun _ => Commitment.length_keccak _))
  have same : machine.commitment.digest.toBytes = machine.commitment.bytes :=
    Commitment.toBytes_digest (length_after machine)
  have given := Supplied.exists mode supply
  cases machine with
  | finished state =>
    exact gives_step_stopped (finished := true) rfl given early start within present' same honest
  | errored state =>
    exact gives_step_stopped (finished := false) rfl given early start within present' same honest
  | running state =>
    have thread := next_running rule
    by_cases last : step = lastStep
    · refine gives_step_running (extra := []) thread given early wellFormed indices within present present'
        (absurd last) same fun mine => ?_
      rw [honest mine, last, witness_last, ite_eq_left rfl, List.append_nil]
    rw [next_running_eq thread early, ite_eq_right last] at rule
    obtain ⟨module, code, instruction, here, codeHere, next, room, result, ended, ran⟩ :=
      defined_parts rule
    refine gives_step_running
      (extra := (instruction.shown (advanced state) module supply blobProof).bytes) thread given
      early wellFormed indices within present present' (fun _ main => ⟨module, code, instruction,
        here, codeHere, next, room, carriedBy (standing_of thread wellFormed indices own) main
          (waiting last instruction (instruction_here here codeHere next)) here
          (List.mem_of_getElem? codeHere) (List.mem_of_getElem? next) known sha256 points
          (fun mine kind eq content given aligned hash word => ?_) ran⟩) same fun mine => ?_
    · subst eq
      exact (provable mine).provable last (instruction_here here codeHere next) here given aligned word
    · rw [honest mine, ite_eq_right last, here, witness_running here codeHere next last]
      rfl

/-! ## The two statements -/

theorem noZero {strings : List Bytes} (none : NoKeccakCollision strings) :
    NoZero (· ∈ strings) := by
  intro string mem _ zero
  apply none.unreserved string mem
  rw [zero]
  decide +kernel

theorem noAbsent {strings : List Bytes} (none : NoKeccakCollision strings) :
    NoAbsent (· ∈ strings) := by
  intro string mem full
  apply none.unreserved string mem
  rw [full]
  decide +kernel

/-- Project the marker checks for the two execution modes from the shared premise. -/
theorem NoAbsent.presence {strings : Bytes → Prop} (clear : NoAbsent strings) {machine : Machine}
    (within : machine.commitment.Within strings) :
    StacksPresent machine ∧ ∀ honest step, WaitingPresent honest step machine := by
  cases machine with
  | errored _ | finished _ => exact ⟨trivial, fun _ _ => trivial⟩
  | running state =>
    have parts := within.content.left.right
    have main : Present state.main :=
      ⟨valuesHash_ne_absent clear (main_within (hash := Thread.valuesHash) parts.left.left),
        framesHash_ne_absent clear (main_within (hash := Thread.framesHash) parts.right)⟩
    have newest : ∀ t ∈ state.cothreads.head?, Present t := by
      cases eq : state.cothreads with
      | nil => exact fun _ h => nomatch h
      | cons _ _ =>
        rintro _ ⟨⟩
        exact ⟨valuesHash_ne_absent clear
            (newest_within (hash := Thread.valuesHash) eq parts.left.left),
          framesHash_ne_absent clear (newest_within (hash := Thread.framesHash) eq parts.right)⟩
    constructor
    · refine ⟨?_, main⟩
      unfold Running.active
      cases state.recovery with
      | none => exact main
      | some _ =>
        cases eq : state.cothreads with
        | nil => exact main
        | cons _ _ => exact newest _ (by rw [eq]; rfl)
    · intro honest step _ instruction _ _
      cases instruction
      case new_cothread => exact newest
      case switch_thread => exact fun _ => newest
      case pop_cothread =>
        refine ⟨fun t mem => (newest t mem).2, fun _ => ?_⟩
        have values := below_within (hash := Thread.valuesHash) parts.left.left
        have frames := below_within (hash := Thread.framesHash) parts.right
        rw [← List.map_tail] at values frames
        cases eq : state.cothreads.tail with
        | nil => exact fun _ h => nomatch h
        | cons _ _ =>
          rintro _ ⟨⟩
          rw [eq] at values frames
          exact ⟨valuesHash_ne_absent clear values.content.left.right,
            framesHash_ne_absent clear frames.content.left.right⟩
      all_goals trivial

theorem isSound : IsSound := by
  intro context step machine supply read checked start ran defined wellFormed none sha256 points
  obtain ⟨⟨hash, proof⟩, one, two⟩ := Option.bind_eq_some_iff.mp ran
  cases two
  have own := none.mono (some := machine.commitment.hashed) fun _ h =>
    List.mem_append_left _ (List.mem_append_right _ h)
  let mode : Mode := {
    honest := False
    strings := (· ∈ proof.opened ++ machine.commitment.hashed)
    clear := fun _ => noZero (none.mono fun _ h => List.mem_append_left _ h)
    supplied := (· ∈ (supply.commitment context.setting).hashed)
    binding := fun _ first second h h' =>
      none.distinct first (List.mem_append.mpr h) second (List.mem_append.mpr h')
    own := (· ∈ machine.commitment.hashed)
    own_le := fun _ h => List.mem_append_right _ h
    own_apart := fun first second h h' => own.distinct first h.1 second h'.1
    sha256 := (· ∈ proof.sha256)
    points := (· ∈ proof.points) }
  have gives := gives_step (mode := mode) (blobProof := []) (proof := { rest := read }) start defined
    wellFormed (fun no => no.elim) (fun _ h => h)
    (((noAbsent own).presence (machine := machine) (fun _ h => h)).2 False step)
    (fun no => no.elim) (fun no => no.elim)
    (fun _ _ h => h) (fun content eq input h => sha256 content eq input h)
    (fun input h => points_of_blobPoint (points input h))
    (fun no => no.elim) fun no => no.elim
  rw [show Reading.step context step machine.commitment.digest { rest := read } = _ from one] at gives
  obtain ⟨other, among, after, rule, same⟩ := gives fun _ =>
    ⟨fun _ h => List.mem_append_left _ h, fun _ h => h, fun _ h => h⟩
  obtain ⟨padding, rfl⟩ := (among.2 id).withSenderPadding
  exact ⟨padding, after, rule, same⟩

/-! ## What the check counts for an honest proof -/

theorem opcode_message {opcode : Nat} (h : operation opcode = some .read_inbox_message) :
    opcode = 0x8021 := by
  obtain ⟨_, _, eq, -⟩ := List.lookup_eq_some_iff.mp h
  have only : ∀ pair ∈ operations, pair.2 = .read_inbox_message → pair.1 = 0x8021 := by
    decide +kernel
  exact only (opcode, .read_inbox_message) (eq ▸ List.mem_append_right _ List.mem_cons_self) rfl

theorem not_message (none : ∀ inbox, instruction ≠ .read_inbox_message inbox) :
    operation instruction.opcode ≠ some .read_inbox_message := fun h => by
  have h := opcode_message h
  revert h
  cases instruction with
  | read_inbox_message inbox => exact absurd rfl (none inbox)
  | load operation _ => cases operation <;> exact Nat.ne_of_beq_eq_false rfl
  | store operation _ => cases operation <;> exact Nat.ne_of_beq_eq_false rfl
  | eqz width => cases width <;> exact Nat.ne_of_beq_eq_false rfl
  | compare width operation => cases width <;> cases operation <;> exact Nat.ne_of_beq_eq_false rfl
  | count width operation => cases width <;> cases operation <;> exact Nat.ne_of_beq_eq_false rfl
  | compute width operation => cases width <;> cases operation <;> exact Nat.ne_of_beq_eq_false rfl
  | convert operation => cases operation <;> exact Nat.ne_of_beq_eq_false rfl
  | _ => exact Nat.ne_of_beq_eq_false rfl

/-- Only the two reads from outside show something that is not in the machine. -/
theorem shown_inside (one : ∀ kind, instruction ≠ .read_preimage kind)
    (two : ∀ inbox, instruction ≠ .read_inbox_message inbox) :
    instruction.shown state module supply blobProof = instruction.shown state module .nothing [] := by
  cases instruction with
  | read_preimage kind => exact absurd rfl (one kind)
  | read_inbox_message inbox => exact absurd rfl (two inbox)
  | _ => rfl

/-- Without a message the instruction fails before it asks for one. -/
theorem no_questions (mine : mode.honest) (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) {inbox : Inbox}
    (none : ∀ supplied index content, supply ≠ .message supplied index content)
    {result : Except Halt Unit} {after : Running}
    (rule : ((Instruction.read_inbox_message inbox).execute context.setting supply).run.run state =
      some (result, after)) {shown shown' : Shown} {answer : Except Halt Unit}
    (start : Popped mode state ((Instruction.read_inbox_message inbox).shown state module
      supply blobProof).bytes 0 shown state)
    (ran : (Operation.run context (Instruction.read_inbox_message inbox).argument.digest
      .read_inbox_message).run.run shown = some (answer, shown')) :
    shown'.proof.questions = shown.proof.questions := by
  -- It would do the same with any message, so what it asks for is not about one.
  have other : ∀ supplied, ((Instruction.read_inbox_message inbox).execute context.setting
      (.message supplied 0 [])).run.run state = some (result, after) := by
    intro supplied
    rw [message_rule, rule_bind_eq] at rule ⊢
    obtain ⟨⟨middle, between⟩, one, two⟩ := Option.bind_eq_some_iff.mp rule
    rw [one]
    cases middle with
    | error _ => exact two
    | ok _ =>
      cases supply with
      | message supplied index content => exact absurd rfl (none _ _ _)
      | _ => cases two
  have start : ∀ supplied, Popped mode state ((Instruction.read_inbox_message inbox).shown state
      module (.message supplied 0 []) blobProof).bytes 0 shown state := by
    intro supplied
    cases supply with
    | message supplied index content => exact absurd rfl (none _ _ _)
    | _ => exact start
  rcases read_inbox_message_questions standing here mine (other .sequencer) (start _) ran with
    same | one
  · exact same
  rcases read_inbox_message_questions standing here mine (other .delayed) (start _) ran with
    same | two
  · exact same
  · cases (List.cons.inj (one.symm.trans two)).1

theorem frugal (mine : mode.honest) (standing : Standing mode state)
    (indices : (Machine.running state).IndicesFit)
    (here : state.modules[state.pc.module.toNat]? = some module)
    {result : Except Halt Unit} {after : Running}
    (rule : (instruction.execute context.setting supply).run.run state = some (result, after)) :
    Frugal mode context supply (instruction.shown state module supply blobProof).bytes state
      instruction := by
  have mem := List.mem_of_getElem? here
  have defined := Option.isSome_iff_exists.mpr ⟨_, rule⟩
  by_cases one : ∃ kind, instruction = .read_preimage kind
  · obtain ⟨kind, rfl⟩ := one
    intro known shown answer shown' opcode start ran
    cases (show some Operation.read_preimage = some known from opcode)
    refine ⟨little_preimage mine standing here defined start ran, fun question old => .inl ?_⟩
    have spent := (Run.Costs.run (quiet := True) .read_preimage (fun _ no => nomatch no) _ _ _ rfl
      ran).2
    rwa [spent.questions trivial] at old
  by_cases two : ∃ inbox, instruction = .read_inbox_message inbox
  · obtain ⟨inbox, rfl⟩ := two
    intro known shown answer shown' opcode start ran
    cases (show some Operation.read_inbox_message = some known from opcode)
    refine ⟨little_message mine standing here defined start ran, fun question asked => ?_⟩
    cases supply with
    | message suppliedInbox index content =>
      rcases read_inbox_message_questions standing here mine rule start ran with same | same
      · exact .inl (same ▸ asked)
      · rw [same] at asked
        rcases List.mem_append.mp asked with new | old
        · exact .inr (questions_asksAbout new)
        · exact .inl old
    | _ => exact .inl (no_questions mine standing here (by rintro _ _ _ ⟨⟩) rule start ran ▸
        asked)
  have one := not_exists.mp one
  have two := not_exists.mp two
  refine frugal_quiet mine ?_ (not_message two)
  rw [shown_inside one two]
  exact Instruction.size_shown (supply := .nothing) indices (standing.modules _ mem)
    ((standing.sizes mine).2 _ mem) (by decide) instruction

theorem short_step (mine : mode.honest) {machine after : Machine}
    (rule : machine.next context.setting step supply = some after) (wellFormed : machine.WellFormed)
    (indices : machine.IndicesFit) (own : machine.commitment.Within mode.own)
    (present : StacksPresent machine) {hash : Hash32}
    {proof : Proof} (ran : Reading.step context step machine.commitment.digest
      { rest := (machine.witness step supply blobProof).bytes } = some (hash, proof)) :
    proof.Short supply := by
  cases machine with
  | finished state => exact short_stopped (finished := true) rfl ran
  | errored state => exact short_stopped (finished := false) rfl ran
  | running state =>
    have thread := next_running rule
    have early := next_step_le rule
    have within : (Machine.running state).commitment.Within mode.strings :=
      fun _ h => mode.own_le _ (own _ h)
    have same : (Machine.running state).commitment.digest.toBytes =
        (Machine.running state).commitment.bytes :=
      Commitment.toBytes_digest (length_after _)
    by_cases last : step = lastStep
    · refine short_running (module := ⟨[], ⟨[], 0⟩, [], [], 0, 0⟩) (code := [])
        (instruction := .nop) (extra := [])
        mine thread wellFormed indices within present (absurd last) same ?_ ran
      rw [last, witness_last, ite_eq_left rfl, List.append_nil]
    rw [next_running_eq thread early, ite_eq_right last] at rule
    obtain ⟨module, code, instruction, here, codeHere, next, room, result, ended, moved⟩ :=
      defined_parts rule
    refine short_running mine thread wellFormed indices within present (fun _ => ⟨here, codeHere, next,
      frugal (blobProof := blobProof) mine (standing_of thread wellFormed (fun _ => indices) own) indices
        here moved⟩) same ?_ ran
    rw [ite_eq_right last, witness_running here codeHere next last]

theorem isComplete : IsComplete := by
  intro context step machine after supply blobProof start rule wellFormed indices provable none
  have own := none.mono (some := machine.commitment.hashed) fun _ h => List.mem_append_left _ h
  obtain ⟨present, waiting⟩ := (noAbsent own).presence (machine := machine) (fun _ h => h)
  have afterPresent := ((noAbsent none).presence (machine := after) fun _ h =>
    List.mem_append_right _ h).1
  let mode : Mode := {
    honest := True
    strings := (· ∈ machine.commitment.hashed)
    clear := fun no => absurd trivial no
    supplied := fun _ => False
    binding := fun no => absurd trivial no
    own := (· ∈ machine.commitment.hashed)
    own_le := fun _ h => h
    own_apart := fun first second h h' => own.distinct first h.1 second h'.1
    sha256 := fun _ => False
    points := fun _ => False }
  have gives := gives_step (mode := mode) (blobProof := blobProof)
    (proof := { rest := (machine.witness step supply blobProof).bytes }) start
    (Option.isSome_iff_exists.mpr ⟨_, rule⟩) wellFormed (fun _ => indices) (fun _ h => h)
    (waiting True step) (fun _ => present)
    (fun _ other rule' => by
      cases rule.symm.trans rule'
      exact afterPresent)
    (fun no => absurd trivial no) (fun _ _ _ no => no.elim) (fun _ no => no.elim)
    (fun _ => provable) fun _ => rfl
  cases ran : Reading.step context step machine.commitment.digest
      { rest := (machine.witness step supply blobProof).bytes } with
  | none =>
    rw [ran] at gives
    exact absurd trivial gives
  | some r =>
    obtain ⟨hash, proof⟩ := r
    rw [ran] at gives
    obtain ⟨other, among, after', rule', same⟩ := gives fun no => absurd trivial no
    cases among.1 trivial
    cases rule.symm.trans rule'
    have short := short_step (mode := mode) trivial rule wellFormed indices (fun _ h => h)
      present ran
    refine ⟨_, Option.bind_eq_some_iff.mpr ⟨_, ran, rfl⟩, same,
      ⟨short.taken, short.folds, short.values⟩, ?_⟩
    rintro _ _ ⟨question, mem, rfl, rfl⟩
    exact short.questions question mem

end Blanc.Nitro.Check
