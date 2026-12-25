import Blanc.Nitro.Wavm.ValidStep

/-!
# Machines of a valid program are typed and have a next one

`Setting.Reaches.typed` is the statement for a reader: every machine that a dispute about a valid
program comes to agrees with its certificate, and `Machine.next` is defined for it.
-/

namespace Blanc.Nitro

open Jaune Execution

variable {certificate : Certificate} {setting : Setting} {supply : Supply} {state : Running}

theorem Running.Continues.stays {instruction : Instruction} {next : Certificate}
    (continues : state.Continues certificate next supply)
    (instruction_eq : state.instruction = some instruction) (other : instruction ≠ .link_module) :
    next = certificate := by
  unfold Running.Continues at continues
  rw [instruction_eq] at continues
  split at continues
  · rename_i h _
    exact absurd (Option.some.inj h) other
  · exact continues.elim
  · exact continues.1
  · exact continues

/--
Every instruction after the first one of a function has a result in a typed machine that it leaves
typed, but for the conditions of the instructions that a certificate does not settle.
-/
theorem Instruction.does {instruction : Instruction} {next : Certificate}
    {types : ModuleCertificate} {module : Module} {own : FunctionCertificate} {before : ThreadType}
    {places : List (Nat × ThreadType)} {values : List Value} {frames : List Frame}
    -- The machine is about to carry out this instruction.
    (at_state : At certificate { state with pc := state.following } state.modules state.following
      ⟨values, frames⟩ state.internalStack)
    (instruction_eq : state.instruction = some instruction)
    (active_eq : state.active = ⟨values, frames⟩)
    (reads : state.Reads setting supply) (settled : state.Settled certificate)
    -- These are the module and the function.
    (types_eq : certificate.modules[state.pc.module.toNat]? = some types)
    (found : state.modules[state.pc.module.toNat]? = some module)
    (valid : types.Valid certificate module)
    (own_eq : certificate.function state.pc = some own) (short : own.code.length < 2 ^ 32)
    -- The instruction agrees with the certificate.
    (next_eq : instruction.next ⟨certificate, types, own, module.tables⟩
      state.pc.instruction.toNat before = some places)
    (places_eq : ∀ place ∈ places, own.code[place.1]? = some (some place.2))
    (holds : certificate.Holds state.pc before.values before.locals frames values)
    (stack : StartWith state.internalStack before.internal) :
    ∃ failing, (state.Continues certificate next supply → failing = next) ∧
      Does failing (instruction.execute setting supply) { state with pc := state.following }
        fun _ after =>
          state.Continues certificate next supply → (Machine.running after).Typed next := by
  -- The types at another place of the function.
  have type_at : ∀ {target : Index} {type}, own.code[target.toNat]? = some (some type) →
      certificate.typeAt { state.pc with instruction := target } = some type := fun h =>
    Option.bind_eq_some_iff.mpr ⟨own, own_eq, by
      dsimp only
      rw [h]
      rfl⟩
  have follows : ∀ {type}, own.code[state.pc.instruction.toNat + 1]? = some (some type) →
      certificate.typeAt state.following = some type := fun h => type_at <| by
    have small := (List.getElem?_eq_some_iff.mp h).1.trans short
    rwa [BitVec.toNat_add, Nat.mod_eq_of_lt (by exact small)]
  obtain ⟨mine, below, rfl, typed, rebuild⟩ := holds.split
  -- What is left to show when the certificate stays the same.
  have same : ∀ {instruction' : Instruction}, instruction' = instruction →
      instruction' ≠ .link_module →
      Does certificate (instruction'.execute setting supply) { state with pc := state.following }
        (fun _ after => state.Continues certificate certificate supply →
          (Machine.running after).Typed certificate) →
      ∃ failing, (state.Continues certificate next supply → failing = next) ∧
        Does failing (instruction'.execute setting supply) { state with pc := state.following }
          fun _ after =>
            state.Continues certificate next supply → (Machine.running after).Typed next := by
    rintro instruction' rfl other h
    have stays := fun h => Running.Continues.stays (certificate := certificate) (next := next)
      (supply := supply) h instruction_eq other
    refine ⟨certificate, fun h => (stays h).symm, h.mono fun _ _ typed continues => ?_⟩
    cases stays continues
    exact typed continues
  -- The instructions with a type.
  have with_type : (do
        let after ← before.apply
          (← instruction.type ⟨certificate, types, own, module.tables⟩ before)
        some [(state.pc.instruction.toNat + 1, after)]) = some places →
      ∃ failing, (state.Continues certificate next supply → failing = next) ∧
        Does failing (instruction.execute setting supply) { state with pc := state.following }
          fun _ after =>
            state.Continues certificate next supply → (Machine.running after).Typed next := by
    intro h1
    obtain ⟨type, type_eq, h2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨after, after_eq, h3⟩ := Option.bind_eq_some_iff.mp h2
    clear h1 h2
    cases h3
    unfold ThreadType.apply at after_eq
    split at after_eq <;> cases after_eq
    rename_i starts
    obtain ⟨rest, values_eq⟩ := starts
    have place := follows (places_eq _ List.mem_cons_self)
    rw [← values_eq] at typed place
    rw [← List.length_reverse (as := type.inputs), List.drop_left] at place
    obtain ⟨args, others, rfl, args_typed, rest_typed⟩ := typed.append_inv
    have outer := rebuild state.following rest others rfl rest_typed
    rw [List.append_assoc] at at_state active_eq
    by_cases link : instruction = .link_module
    · subst link
      cases type_eq
      obtain ⟨address, rfl, address_typed⟩ := args_typed.one
      obtain ⟨address, rfl⟩ := address_typed.i32
      exact Instruction.does_link at_state instruction_eq active_eq reads settled found place stack
        fun x => outer.under (values := [.i32 x]) (types := [.i32]) (.cons (.inl rfl) .nil)
    · exact same rfl link <| Instruction.does_type at_state instruction_eq active_eq reads settled
        types_eq found valid own_eq link type_eq args_typed place stack outer
  -- What is left to show at a place inside the function.
  have done : ∀ {after modules target type changed internal},
      At certificate after modules { state.pc with instruction := target }
        ⟨changed ++ below, frames⟩ internal →
      certificate.typeAt { state.pc with instruction := target } = some type →
      type.locals = before.locals → HaveTypes changed type.values →
      StartWith internal type.internal → (Machine.running after).Typed certificate :=
    fun at_after place locals typed stack =>
      at_after.typed <| .inside place stack <| locals ▸ rebuild _ _ _ rfl typed
  cases instruction with
  | unreachable => exact same rfl nofun at_state.fail
  | halt_and_set_finished => exact same rfl nofun does_finish
  | «return» =>
    refine same rfl nofun ?_
    unfold Instruction.next at next_eq
    dsimp only at next_eq
    split at next_eq <;> cases next_eq
    rename_i conditions
    obtain ⟨has_frame, results⟩ := conditions
    obtain ⟨ls, ls_eq⟩ := Option.isSome_iff_exists.mp has_frame
    rw [results, ls_eq] at holds
    refine does_bind <| at_state.getThread ?_
    generalize mine ++ below = values at holds at_state
    cases holds with
    | outermost function _ _ returnTo typed =>
      refine does_bind <| at_state.setThread fun _ h1 => ?_
      rw [returnTo]
      exact h1.fail
    | called function _ _ returnTo typed place outer =>
      cases own_eq.symm.trans function
      refine does_bind <| at_state.setThread fun _ h1 => ?_
      rw [returnTo]
      exact h1.goTo fun _ h2 _ => h2.typed <| .inside place startWith_nil <| outer.under typed
  | drop =>
    refine same rfl nofun ?_
    unfold Instruction.next at next_eq
    dsimp only at next_eq
    split at next_eq <;> cases next_eq
    rename_i values_eq
    rw [values_eq] at typed
    rcases typed with _ | ⟨-, typed⟩
    exact does_bind <| at_state.pop fun _ h1 => does_pure fun _ =>
      done h1 (follows (places_eq _ List.mem_cons_self)) rfl typed stack
  | select =>
    refine same rfl nofun ?_
    unfold Instruction.next at next_eq
    dsimp only at next_eq
    split at next_eq <;> try cases next_eq
    split at next_eq <;> cases next_eq
    rename_i values_eq alike
    rw [values_eq] at typed
    rcases typed with _ | ⟨number, _ | ⟨upper, _ | ⟨lower, typed⟩⟩⟩
    refine does_bind <| at_state.popInteger (width := .w32) number fun condition _ h1 =>
      does_bind <| h1.pop fun _ h2 => does_bind <| h2.pop fun _ h3 => h3.push fun _ h4 _ =>
      done (changed := _ :: _) h4 (follows (places_eq _ List.mem_cons_self)) rfl
        (.cons ?_ typed) stack
    split
    · exact alike ▸ upper
    · exact lower
  | dup =>
    refine same rfl nofun ?_
    unfold Instruction.next at next_eq
    dsimp only at next_eq
    split at next_eq <;> cases next_eq
    rename_i values_eq
    rw [values_eq] at typed
    rcases typed with _ | ⟨top, typed⟩
    exact does_bind <| at_state.pop fun _ h1 => does_bind <| h1.push fun _ h2 =>
      h2.push fun _ h3 _ => done (changed := _ :: _ :: _) h3
        (follows (places_eq _ List.mem_cons_self)) rfl (.cons top (.cons top typed)) stack
  | move_to_internal =>
    refine same rfl nofun ?_
    unfold Instruction.next at next_eq
    dsimp only at next_eq
    split at next_eq <;> cases next_eq
    rename_i values_eq
    rw [values_eq] at typed
    rcases typed with _ | ⟨top, typed⟩
    refine does_bind <| at_state.pop fun _ h1 => does_bind <| does_get ?_
    rw [h1.internal_eq]
    exact h1.setInternal fun _ h2 _ =>
      done h2 (follows (places_eq _ List.mem_cons_self)) rfl typed (.cons top stack)
  | move_from_internal =>
    refine same rfl nofun ?_
    unfold Instruction.next at next_eq
    dsimp only at next_eq
    split at next_eq <;> cases next_eq
    rename_i internal_eq
    rw [internal_eq] at stack
    refine does_bind <| does_get ?_
    dsimp only
    generalize state.internalStack = internal at stack at_state
    cases internal with
    | nil => cases stack
    | cons value internal =>
      rcases stack with _ | ⟨top, stack⟩
      exact does_bind <| at_state.setInternal fun _ h1 => h1.push fun _ h2 _ =>
        done (changed := _ :: _) h2 (follows (places_eq _ List.mem_cons_self)) rfl
          (.cons top typed) stack
  | jump target =>
    refine same rfl nofun ?_
    cases next_eq
    exact does_bind <| does_get <| at_state.goTo fun _ h1 _ =>
      done h1 (type_at (places_eq _ List.mem_cons_self)) rfl typed stack
  | jump_if target =>
    refine same rfl nofun ?_
    unfold Instruction.next at next_eq
    dsimp only at next_eq
    split at next_eq <;> cases next_eq
    rename_i values_eq
    rw [values_eq] at typed
    rcases typed with _ | ⟨number, typed⟩
    refine does_bind <| at_state.popInteger (width := .w32) number fun condition _ h1 => ?_
    dsimp only
    split
    · refine does_bind <| does_get ?_
      rw [h1.pc_eq]
      exact h1.goTo fun _ h2 _ =>
        done h2 (type_at (places_eq _ List.mem_cons_self)) rfl typed stack
    · exact does_pure fun _ => done h1
        (follows (places_eq _ (List.mem_cons_of_mem _ List.mem_cons_self))) rfl typed stack
  | init_frame => cases next_eq
  | switch_thread offset =>
    refine same rfl nofun <| does_bind <| does_get ?_
    dsimp only
    split
    · exact does_bind at_state.fail
    rename_i conditions
    obtain ⟨cothread, conditions⟩ := not_or.mp conditions
    have continues : state.Continues certificate certificate supply →
        certificate.ThreadTyped state.following state.internalStack
          (if offset = 0 then state.main else state.cothreads.headD state.main) := by
      intro h
      unfold Running.Continues at h
      rw [instruction_eq] at h
      exact h.2
    split
    · rename_i zero
      refine does_set fun h => ⟨at_state.program, ?_, fun _ h => by cases h⟩
      have h := continues h
      rwa [ite_eq_left zero] at h
    · rename_i nonzero
      unfold Instruction.next at next_eq
      dsimp only at next_eq
      rw [ite_eq_right nonzero] at next_eq
      cases next_eq
      have place := places_eq _ List.mem_cons_self
      have small : state.pc.instruction.toNat + offset.toNat < 2 ^ 32 :=
        (List.getElem?_eq_some_iff.mp place).1.trans short
      have main : state.recovery = none :=
        Option.not_isSome_iff_eq_none.mp fun h => conditions ⟨fun _ => nonzero, fun _ => h⟩
      have fits : state.following.instruction.toNat + offset.toNat < 2 ^ 32 := by
        have := (List.getElem?_eq_some_iff.mp place).1
        unfold Running.following
        dsimp only at this ⊢
        rw [BitVec.toNat_add]
        exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mod_le _ _) _) (by
          change state.pc.instruction.toNat + 1 + offset.toNat < _
          omega)
      refine does_bind <| does_addIndex fits <| does_set fun h => ⟨at_state.program, ?_, ?_⟩
      · have h := continues h
        rwa [ite_eq_right nonzero] at h
      · rintro _ ⟨⟩
        refine ⟨cothread, ?_⟩
        have back : state.following.instruction + offset - 1 = state.pc.instruction + offset := by
          unfold Running.following
          dsimp only
          bv_omega
        rw [back]
        unfold Running.active at active_eq
        rw [main] at active_eq
        dsimp only at active_eq
        rw [active_eq]
        refine .inside (type := { before with internal := [] })
          (type_at (target := state.pc.instruction + offset) ?_) startWith_nil <|
          rebuild _ _ _ rfl typed
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt small]
        exact place
  | _ => exact with_type next_eq

/--
A step has a result if its instruction has one.
-/
theorem Running.next_of_does {instruction : Instruction} {next : Certificate}
    (instruction_eq : state.instruction = some instruction)
    (small : state.pc.instruction.toNat + 1 < 2 ^ 32)
    (h : ∃ failing, (state.Continues certificate next supply → failing = next) ∧
      Does failing (instruction.execute setting supply) { state with pc := state.following }
        fun _ after =>
          state.Continues certificate next supply → (Machine.running after).Typed next) :
    ∃ after, state.next setting supply = some after ∧
      (state.Continues certificate next supply → after.Typed next) := by
  obtain ⟨failing, failing_eq, h⟩ := h
  have all : Does failing ((do
        let pc := state.pc
        goTo { pc with instruction := ← addIndex pc.instruction 1 }) >>= fun _ =>
          instruction.execute setting supply) state fun _ after =>
      state.Continues certificate next supply → (Machine.running after).Typed next :=
    does_bind <| does_bind <| does_addIndex small <| does_bind <| does_get <| does_set h
  obtain ⟨result, after, ran, holds⟩ := all
  have rule : ∀ {machine}, (match (result, after) with
      | (.ok _, after) => some (.running after)
      | (.error .finish, after) => some (.finished after.globalState)
      | (.error .failure, after) => some after.afterFailure : Option Machine) = some machine →
      state.next setting supply = some machine := fun h =>
    Option.bind_eq_some_iff.mpr
      ⟨instruction, instruction_eq, Option.bind_eq_some_iff.mpr ⟨(result, after), ran, h⟩⟩
  rcases result with (_ | _) | _
  · exact ⟨_, rule rfl, fun continues => failing_eq continues ▸ holds⟩
  · exact ⟨_, rule rfl, fun _ => trivial⟩
  · exact ⟨_, rule rfl, holds⟩

/--
A typed machine that is running has a next one, which is typed.
-/
theorem Running.Typed.next {next : Certificate} (typed : state.Typed certificate)
    (reads : state.Reads setting supply) (settled : state.Settled certificate) :
    ∃ after, state.next setting supply = some after ∧
      (state.Continues certificate next supply → after.Typed next) := by
  have ⟨own, own_eq⟩ : ∃ own, certificate.function state.pc = some own := by
    generalize state.active = thread, typed.thread = h
    cases h with
    | entering function => exact ⟨_, function⟩
    | inside type =>
      obtain ⟨own, own_eq, -⟩ := Option.bind_eq_some_iff.mp type
      exact ⟨own, own_eq⟩
  obtain ⟨types, types_eq, at_own⟩ := Option.bind_eq_some_iff.mp own_eq
  obtain ⟨module, found, valid⟩ := Lift.forall₂_getElem? typed.program.modules types_eq
  obtain ⟨code, code_eq, code_valid⟩ := Lift.forall₂_getElem? valid.functions at_own
  have instruction_eq : ∀ {instruction}, code[state.pc.instruction.toNat]? = some instruction →
      state.instruction = some instruction := fun h =>
    Option.bind_eq_some_iff.mpr ⟨module, found, Option.bind_eq_some_iff.mpr ⟨code, code_eq, h⟩⟩
  have at_state : At certificate { state with pc := state.following } state.modules
      state.following state.active state.internalStack :=
    ⟨typed.program, rfl, rfl, rfl, rfl, typed.recovery⟩
  have thread_typed := typed.thread
  generalize active_eq : state.active = thread at thread_typed at_state
  cases thread_typed with
  | @entering function internals caller returnTo values frames function_eq first holds =>
    cases own_eq.symm.trans function_eq
    obtain ⟨locals, frame_eq, two⟩ := code_valid.entry
    obtain ⟨instruction, head, frame_eq⟩ := Option.bind_eq_some_iff.mp frame_eq
    unfold Instruction.frameTypes at frame_eq
    split at frame_eq <;> cases frame_eq
    have zero : state.pc.instruction.toNat = 0 := by
      rw [first]
      rfl
    have code_zero : code[state.pc.instruction.toNat]? = some (.init_frame locals) := by
      rw [zero, ← List.head?_eq_getElem?]
      exact head
    have place : certificate.typeAt state.following =
        some ⟨own.type.inputs.reverse, [], some locals⟩ := by
      refine Option.bind_eq_some_iff.mpr ⟨own, own_eq, ?_⟩
      have second : own.code[1]? = some (some ⟨own.type.inputs.reverse, [], some locals⟩) := by
        have : (own.code.take 2)[1]? = _ := congrArg (·[1]?) two
        rwa [List.getElem?_take_of_lt (by decide)] at this
      unfold Running.following
      dsimp only
      rw [first]
      change (own.code[1]? >>= id) = _
      rw [second]
      rfl
    refine Running.next_of_does (instruction_eq code_zero) (by rw [zero]; decide)
      ⟨certificate, fun h => (h.stays (instruction_eq code_zero) nofun).symm, ?_⟩
    refine does_bind <| at_state.popI32 fun _ h1 => does_bind <| h1.popI32 fun _ h2 =>
      does_bind <| h2.pop fun _ h3 => does_bind <| h3.getThread <| h3.setThread fun _ h4 h => ?_
    cases h.stays (instruction_eq code_zero) nofun
    obtain ⟨frame, outer, ⟨⟩, -, -, rebuild⟩ := holds.frame own_eq
    obtain ⟨mine, below, rfl, mine_typed, move⟩ := (rebuild _ _ startWith_initial).split
    exact h4.typed <| .inside place startWith_nil <| move _ _ _ rfl mine_typed
  | @inside type _ type_eq stack holds =>
    obtain ⟨own', own_eq', entry⟩ := Option.bind_eq_some_iff.mp type_eq
    cases own_eq.symm.trans own_eq'
    obtain ⟨entry, entry_eq, rfl⟩ := Option.bind_eq_some_iff.mp entry
    have small : state.pc.instruction.toNat < code.length :=
      code_valid.length ▸ (List.getElem?_eq_some_iff.mp entry_eq).1
    obtain ⟨places, next_eq, places_eq⟩ := code_valid.steps _ small _
      (List.getElem?_eq_getElem small) type (by rw [entry_eq]; rfl)
    have eq := instruction_eq (List.getElem?_eq_getElem small)
    exact Running.next_of_does eq (Nat.lt_of_le_of_lt small code_valid.short)
      (Instruction.does at_state eq active_eq reads settled types_eq found valid own_eq
        (code_valid.length ▸ code_valid.short) next_eq places_eq holds stack)

/--
A valid program starts in a typed machine.
-/
theorem Setting.start_typed (valid : certificate.Valid setting.program)
    (globalState : GlobalState) : (setting.start globalState).Typed certificate := by
  obtain ⟨function, function_eq, inputs⟩ := valid.start
  refine ⟨valid, .entering function_eq rfl ?_, fun _ h => by cases h⟩
  exact .outermost function_eq startWith_nil (.inl rfl) rfl (inputs ▸ .nil)

/--
A typed machine has a next one, which is typed.
-/
theorem Machine.Typed.next {initial next : Certificate} {step : Nat} {machine : Machine}
    (valid : initial.Valid setting.program) (typed : machine.Typed certificate)
    (within : step ≤ lastStep) (reads : machine.Reads setting supply)
    (settled : machine.Settled certificate) :
    ∃ after, machine.next setting step supply = some after ∧
      (machine.Continues initial certificate next supply → after.Typed next) := by
  unfold Machine.next
  rw [ite_eq_right (Nat.not_lt.mpr within)]
  cases machine with
  | finished globalState =>
    dsimp only
    split
    · refine ⟨_, rfl, fun h => ?_⟩
      cases h
      exact setting.start_typed valid globalState
    · exact ⟨_, rfl, fun _ => trivial⟩
  | errored globalState => exact ⟨_, rfl, fun _ => trivial⟩
  | running state =>
    have guarded : (guard (state.recovery.isSome → state.cothreads ≠ []) : Option Unit) =
        some () :=
      ite_eq_left fun some =>
        have ⟨place, eq⟩ := Option.isSome_iff_exists.mp some
        (typed.recovery place eq).1
    dsimp only
    rw [guarded]
    change ∃ after, (if step = lastStep then _ else _) = some after ∧ _
    split
    · exact ⟨_, rfl, fun _ => trivial⟩
    · exact Running.Typed.next typed reads settled

/--
**The machines of a valid program are typed, and they have a next one.** Take a program that is
valid with the certificate `initial`, and any machine that a dispute about it comes to by steps that
meet the conditions of the instructions that a certificate does not settle.
-/
theorem Setting.Reaches.typed {initial : Certificate} {step : Nat} {machine : Machine}
    -- The program is valid.
    (valid : initial.Valid setting.program)
    -- The dispute comes to this machine, whose certificate is now this one.
    (reached : setting.Reaches initial step certificate machine) :
    -- The machine agrees with its certificate.
    machine.Typed certificate ∧
      -- It has a next one, if this is a step of the dispute with what it reads and what it needs.
      ∀ supply, step ≤ lastStep → machine.Reads setting supply → machine.Settled certificate →
        (machine.next setting step supply).isSome := by
  have typed : machine.Typed certificate := by
    induction reached with
    | start globalState => exact setting.start_typed valid globalState
    | finished => trivial
    | @step step _ _ _ _ _ _ reads settled continues rule ih =>
      have within : step ≤ lastStep := by
        by_contra late
        unfold Machine.next at rule
        rw [ite_eq_left (Nat.not_le.mp late)] at rule
        cases rule
      obtain ⟨after, eq, h⟩ := Machine.Typed.next valid ih within reads settled
      cases eq.symm.trans rule
      exact h continues
  refine ⟨typed, fun supply within reads settled => ?_⟩
  obtain ⟨after, eq, -⟩ :=
    Machine.Typed.next (next := certificate) valid typed within reads settled
  exact Option.isSome_iff_exists.mpr ⟨after, eq⟩

end Blanc.Nitro
