import Blanc.Nitro.Wavm.ValidRules

/-!
# Every instruction of a typed machine has a result

`Instruction.does_type` is about the instructions that have a type, and `Instruction.does` about all
that can come after the first instruction of a function.
-/

namespace Blanc.Nitro

open Jaune Execution

theorem Load.value_typed (operation : Load) (x : Nat) :
    (operation.value x).HasType operation.type := by
  cases operation <;> exact .inl rfl

theorem Store.bytes_typed (operation : Store) {value : Value} (h : value.HasType operation.type) :
    ∃ bytes, operation.bytes value = some bytes := by
  cases operation <;> first
    | (obtain ⟨x, rfl⟩ := Value.HasType.i32 h; exact ⟨_, rfl⟩)
    | (obtain ⟨x, rfl⟩ := Value.HasType.i64 h; exact ⟨_, rfl⟩)
    | (obtain ⟨x, rfl⟩ := Value.HasType.f32 h; exact ⟨_, rfl⟩)
    | (obtain ⟨x, rfl⟩ := Value.HasType.f64 h; exact ⟨_, rfl⟩)

theorem Conversion.apply_typed (operation : Conversion) {value : Value}
    (h : value.HasType operation.source) :
    ∃ result, operation.apply value = some result ∧ result.HasType operation.target := by
  cases operation <;> first
    | (obtain ⟨x, rfl⟩ := Value.HasType.i32 h; exact ⟨_, rfl, .inl rfl⟩)
    | (obtain ⟨x, rfl⟩ := Value.HasType.i64 h; exact ⟨_, rfl, .inl rfl⟩)
    | (obtain ⟨x, rfl⟩ := Value.HasType.f32 h; exact ⟨_, rfl, .inl rfl⟩)
    | (obtain ⟨x, rfl⟩ := Value.HasType.f64 h; exact ⟨_, rfl, .inl rfl⟩)

variable {certificate : Certificate}

theorem ModuleCertificate.Valid.setMemory {types : ModuleCertificate} {module : Module}
    (h : types.Valid certificate module) (memory : Memory) :
    types.Valid certificate { module with memory } := { h with }

theorem Certificate.function_eq {pc : ProgramCounter} {module : ModuleCertificate}
    {function : FunctionCertificate} (found : certificate.modules[pc.module.toNat]? = some module)
    (at_function : module.functions[pc.function.toNat]? = some function) :
    certificate.function pc = some function :=
  Option.bind_eq_some_iff.mpr ⟨module, found, at_function⟩

/-! ## A larger program -/

variable {added : ModuleCertificate}

theorem Certificate.link_module {i : Nat} {module : ModuleCertificate}
    (h : certificate.modules[i]? = some module) :
    (certificate.link added).modules[i]? = some module :=
  (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1).trans h

theorem Certificate.link_function {pc : ProgramCounter} {function : FunctionCertificate}
    (h : certificate.function pc = some function) :
    (certificate.link added).function pc = some function := by
  obtain ⟨module, found, h⟩ := Option.bind_eq_some_iff.mp h
  exact Certificate.function_eq (Certificate.link_module found) h

theorem Certificate.link_typeAt {pc : ProgramCounter} {type : ThreadType}
    (h : certificate.typeAt pc = some type) : (certificate.link added).typeAt pc = some type := by
  obtain ⟨function, found, h⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨function, Certificate.link_function found, h⟩

theorem FunctionCertificate.CallerFits.link {function : FunctionCertificate} {frame : Frame}
    (h : function.CallerFits certificate frame) :
    function.CallerFits (certificate.link added) frame :=
  h.imp_right fun ⟨module, found, h⟩ => ⟨module, Certificate.link_module found, h⟩

theorem Certificate.Holds.link {pc : ProgramCounter} {types : List ValueType}
    {locals : Option (List ValueType)} {frames : List Frame} {values : List Value}
    (h : certificate.Holds pc types locals frames values) :
    (certificate.link added).Holds pc types locals frames values := by
  induction h with
  | bare typed => exact .bare typed
  | outermost function locals caller returnTo typed =>
    exact .outermost (Certificate.link_function function) locals caller.link returnTo typed
  | called function locals caller returnTo typed place _ ih =>
    exact .called (Certificate.link_function function) locals caller.link returnTo typed
      (Certificate.link_typeAt place) ih

theorem Certificate.ThreadTyped.link {pc : ProgramCounter} {internal : List Value} {thread : Thread}
    (h : certificate.ThreadTyped pc internal thread) :
    (certificate.link added).ThreadTyped pc internal thread := by
  cases h with
  | entering function first holds =>
    exact .entering (Certificate.link_function function) first holds.link
  | inside type stack holds => exact .inside (Certificate.link_typeAt type) stack holds.link

theorem Instruction.type_link {module : ModuleCertificate} {function : FunctionCertificate}
    {tables : List Table} {before : ThreadType} {instruction : Instruction} {type : FunctionType}
    (h : instruction.type ⟨certificate, module, function, tables⟩ before = some type) :
    instruction.type ⟨certificate.link added, module, function, tables⟩ before = some type := by
  cases instruction with
  | cross_module_call | cross_module_forward =>
    obtain ⟨called, found, h⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨called, Certificate.link_module found, h⟩
  | _ => exact h

theorem Instruction.next_link {module : ModuleCertificate} {function : FunctionCertificate}
    {tables : List Table} {before : ThreadType} {instruction : Instruction} {number : Nat}
    {after : List (Nat × ThreadType)}
    (h : instruction.next ⟨certificate, module, function, tables⟩ number before = some after) :
    instruction.next ⟨certificate.link added, module, function, tables⟩ number before =
      some after := by
  cases instruction with
  | cross_module_call | cross_module_forward =>
    obtain ⟨type, found, h⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨type, Instruction.type_link found, h⟩
  | _ => exact h

theorem ModuleCertificate.Valid.link {types : ModuleCertificate} {module : Module}
    (h : types.Valid certificate module) : types.Valid (certificate.link added) module :=
  { h with
    functions := h.functions.imp fun _ _ valid => { valid with
      steps := fun number small instruction at_code before at_type =>
        have ⟨after, next, places⟩ := valid.steps number small instruction at_code before at_type
        ⟨after, Instruction.next_link next, places⟩ } }

theorem Certificate.Valid.link {modules : List Module} {linked : Module}
    (h : certificate.Valid modules) (valid : added.Valid (certificate.link added) linked) :
    (certificate.link added).Valid (modules ++ [linked]) where
  modules := List.rel_append (h.modules.imp fun _ _ valid => valid.link) (.cons valid .nil)
  start :=
    have ⟨function, found, inputs⟩ := h.start
    ⟨function, Certificate.link_function found, inputs⟩

/-! ## Calls -/

variable {state : Running} {modules : List Module} {pc : ProgramCounter} {internal : List Value}
  {frames : List Frame} {args below : List Value} {rest : List ValueType}
  {locals : Option (List ValueType)}

/--
A machine that has made a call is typed.
-/
theorem Execution.At.entered {number function caller internals : Index}
    {callee : FunctionCertificate}
    (at_state : At certificate state modules ⟨number, function, 0⟩
      ⟨.i32 internals :: .i32 caller :: .internalRef pc :: (args ++ below), frames⟩ internal)
    (found : certificate.function ⟨number, function, 0⟩ = some callee)
    (fits : callee.CallerFits certificate ⟨.internalRef pc, [], caller, internals⟩)
    (args_typed : HaveTypes args callee.type.inputs.reverse)
    (place : certificate.typeAt pc = some ⟨callee.type.outputs.reverse ++ rest, [], locals⟩)
    (outer : certificate.Holds pc rest locals frames below) :
    (Machine.running state).Typed certificate :=
  at_state.typed <| .entering found rfl <|
    .called found startWith_nil fits rfl args_typed place outer

/--
A call on behalf of the caller leaves a typed machine.
-/
theorem Execution.At.calledForCaller {number function : Index} {callee own : FunctionCertificate}
    {ls : List ValueType}
    (at_state : At certificate state modules pc ⟨args ++ below, frames⟩ internal)
    (own_eq : certificate.function pc = some own)
    (found : certificate.function ⟨number, function, 0⟩ = some callee)
    (needs : callee.callerInternals ≤ own.callerInternals)
    (args_typed : HaveTypes args callee.type.inputs.reverse)
    (place : certificate.typeAt pc = some ⟨callee.type.outputs.reverse ++ rest, [], some ls⟩)
    (outer : certificate.Holds pc rest (some ls) frames below) :
    Does certificate (Execution.callForCaller number function) state fun _ after =>
      (Machine.running after).Typed certificate := by
  obtain ⟨frame, others, rfl, -, fits, -⟩ := outer.frame own_eq
  exact at_state.callForCaller fun _ h => h.entered found
    (fits.imp_right fun ⟨module, found, offset, count⟩ =>
      ⟨module, found, offset, needs.trans count⟩)
    args_typed place outer

/-! ## Instructions with a type -/

theorem ModuleCertificate.Valid.internal_lt {types : ModuleCertificate} {module : Module}
    (h : types.Valid certificate module) {number : Nat} {callee : FunctionCertificate}
    (found : types.functions[types.internalsOffset.toNat + number]? = some callee) :
    module.internalsOffset.toNat + number < 2 ^ 32 := by
  have small := (List.getElem?_eq_some_iff.mp found).1
  rw [h.functions.length_eq, ← h.internalsOffset] at small
  exact small.trans h.functionCount

theorem ModuleCertificate.Valid.internal_function {types : ModuleCertificate} {module : Module}
    (h : types.Valid certificate module) {number : Index} {callee : FunctionCertificate}
    (found : types.functions[types.internalsOffset.toNat + number.toNat]? = some callee) :
    types.functions[(module.internalsOffset + number).toNat]? = some callee := by
  rwa [BitVec.toNat_add, Nat.mod_eq_of_lt (h.internal_lt found), h.internalsOffset]

/--
The cothreads can change while the main thread runs.
-/
theorem Execution.At.withCothreads {thread : Thread} {cothreads : List Thread}
    (at_state : At certificate state modules pc thread internal) (main : state.recovery = none) :
    At certificate { state with cothreads } modules pc thread internal := by
  obtain ⟨program, modules_eq, pc_eq, thread_eq, internal_eq, -⟩ := at_state
  refine ⟨program, modules_eq, pc_eq, ?_, internal_eq, fun _ h => by rw [main] at h; cases h⟩
  unfold Running.active at thread_eq ⊢
  rw [main] at thread_eq ⊢
  exact thread_eq

theorem Execution.At.deliver {module : Module} {types : ModuleCertificate} {address : Nat}
    {piece : Bytes} {values : List Value} {post : Unit → Running → Prop}
    (at_state : At certificate state modules pc ⟨values, frames⟩ internal)
    (types_eq : certificate.modules[pc.module.toNat]? = some types)
    (found : modules[pc.module.toNat]? = some module) (valid : types.Valid certificate module)
    (h : ∀ after modules value, value.HasType .i32 →
      At certificate after modules pc ⟨value :: values, frames⟩ internal → post () after) :
    Does certificate (Execution.deliver address piece) state post :=
  does_bind <| at_state.getModule found <| does_bind <| at_state.orFail fun memory _ =>
    does_bind <| at_state.setModule types_eq (valid.setMemory memory) fun _ h1 =>
      h1.push fun _ h2 => h _ _ _ (.inl rfl) h2

/--
An instruction with a type has a result in a typed machine that it leaves typed, but for the
conditions of the instructions that a certificate does not settle.
-/
theorem Instruction.does_type {setting : Setting} {supply : Supply} {instruction : Instruction}
    {types : ModuleCertificate} {module : Module} {own : FunctionCertificate} {before : ThreadType}
    {type : FunctionType}
    -- The machine is about to carry out this instruction, and it has the arguments.
    (at_state : At certificate { state with pc := state.following } state.modules state.following
      ⟨args ++ below, frames⟩ state.internalStack)
    (instruction_eq : state.instruction = some instruction)
    (active_eq : state.active = ⟨args ++ below, frames⟩)
    (reads : state.Reads setting supply) (settled : state.Settled certificate)
    -- These are the module and the function.
    (types_eq : certificate.modules[state.pc.module.toNat]? = some types)
    (found : state.modules[state.pc.module.toNat]? = some module)
    (valid : types.Valid certificate module)
    (own_eq : certificate.function state.following = some own)
    -- The instruction agrees with the certificate. Adding a module is dealt with below.
    (not_link : instruction ≠ .link_module)
    (type_eq : instruction.type ⟨certificate, types, own, module.tables⟩ before = some type)
    (args_typed : HaveTypes args type.inputs.reverse)
    (place : certificate.typeAt state.following =
      some ⟨type.outputs.reverse ++ rest, before.internal, before.locals⟩)
    (stack : StartWith state.internalStack before.internal)
    (outer : certificate.Holds state.following rest before.locals frames below) :
    Does certificate (instruction.execute setting supply) { state with pc := state.following }
      fun _ after => state.Continues certificate certificate supply →
        (Machine.running after).Typed certificate := by
  have done : ∀ {after modules results}, HaveTypes results type.outputs.reverse →
      At certificate after modules state.following ⟨results ++ below, frames⟩ state.internalStack →
      state.Continues certificate certificate supply → (Machine.running after).Typed certificate :=
    fun typed h _ => h.typed <| .inside place stack <| outer.under typed
  have done_nil : ∀ {after modules}, type.outputs = [] →
      At certificate after modules state.following ⟨below, frames⟩ state.internalStack →
      state.Continues certificate certificate supply → (Machine.running after).Typed certificate :=
    fun none h => done (results := []) (none ▸ .nil) h
  have done_one : ∀ {after modules value a}, type.outputs = [a] → value.HasType a →
      At certificate after modules state.following ⟨value :: below, frames⟩ state.internalStack →
      state.Continues certificate certificate supply → (Machine.running after).Typed certificate :=
    fun {_ _ value _} one typed h => done (results := [value]) (one ▸ .cons typed .nil) h
  have word : ∀ address, state.word address = module.memory.readWord address.toNat := by
    intro address
    unfold Running.word
    rw [found]
    rfl
  cases instruction with
  | nop =>
    cases type_eq
    cases List.forall₂_nil_right_iff.mp args_typed
    exact does_pure <| done_nil rfl at_state
  | call function =>
    obtain ⟨callee, callee_eq, type_eq⟩ := Option.bind_eq_some_iff.mp type_eq
    unfold Context.callForCaller at type_eq
    split at type_eq <;> cases type_eq
    rename_i conditions
    obtain ⟨frame, empty, needs⟩ := conditions
    obtain ⟨ls, ls_eq⟩ := Option.isSome_iff_exists.mp frame
    rw [empty, ls_eq] at place
    rw [ls_eq] at outer
    exact does_bind <| does_get <| (at_state.calledForCaller own_eq
      (Certificate.function_eq (pc := ⟨state.pc.module, function, 0⟩) types_eq callee_eq) needs
      args_typed place outer).mono fun _ _ h _ => h
  | call_indirect number called =>
    obtain ⟨table, table_eq, type_eq⟩ := Option.bind_eq_some_iff.mp type_eq
    split at type_eq <;> cases type_eq
    rename_i conditions
    obtain ⟨frame, empty, needs⟩ := conditions
    obtain ⟨ls, ls_eq⟩ := Option.isSome_iff_exists.mp frame
    rw [empty, ls_eq] at place
    rw [ls_eq] at outer
    rw [List.reverse_append] at args_typed
    obtain ⟨_, args, rfl, first, args_typed'⟩ := args_typed.append_inv
    obtain ⟨_, rfl, index_typed⟩ := HaveTypes.one first
    refine does_bind <| at_state.popInteger (width := .w32) index_typed fun index _ h1 =>
      does_bind <| h1.getModule found <| does_bind <| does_orInvalid table_eq <|
      does_bind <| h1.orFail fun element element_eq => ?_
    have right := valid.tables table (List.mem_of_getElem? table_eq) element
      (List.mem_of_getElem? element_eq)
    have needs := needs element (List.mem_of_getElem? element_eq)
    dsimp only
    split
    · exact does_bind h1.fail
    · rename_i same
      cases not_not.mp same
      rcases right with empty | ⟨callee, callee_mem, type_eq⟩
      · rw [empty]
        exact h1.fail
      · have callee_eq := callee_mem
        unfold TableElement.callee at callee_eq
        split at callee_eq
        · rename_i function value_eq
          rw [value_eq]
          rw [← type_eq] at place args_typed'
          refine does_bind <| does_get <| ?_
          rw [h1.pc_eq]
          exact (At.calledForCaller h1 own_eq
            (Certificate.function_eq (pc := ⟨state.pc.module, function, 0⟩) types_eq callee_eq)
            (needs callee callee_mem) args_typed' place outer).mono fun _ _ h _ => h
        · cases callee_eq
  | local_get index =>
    obtain ⟨ls, ls_eq, type_eq⟩ := Option.bind_eq_some_iff.mp type_eq
    obtain ⟨a, at_index, ⟨⟩⟩ := Option.bind_eq_some_iff.mp type_eq
    cases List.forall₂_nil_right_iff.mp args_typed
    rw [ls_eq] at outer
    obtain ⟨frame, others, rfl, locals_typed, -, -⟩ := outer.frame own_eq
    obtain ⟨value, value_eq, typed⟩ := locals_typed.lookup at_index
    exact does_bind <| at_state.getFrame <| does_bind <| does_orInvalid value_eq <|
      at_state.push fun _ h => done_one rfl typed h
  | local_set index =>
    obtain ⟨ls, ls_eq, type_eq⟩ := Option.bind_eq_some_iff.mp type_eq
    obtain ⟨a, at_index, ⟨⟩⟩ := Option.bind_eq_some_iff.mp type_eq
    obtain ⟨value, rfl, typed⟩ := args_typed.one
    rw [ls_eq] at outer
    obtain ⟨frame, others, rfl, locals_typed, -, rebuild⟩ := outer.frame own_eq
    obtain ⟨old, old_eq, -⟩ := locals_typed.lookup at_index
    refine does_bind <| at_state.pop fun _ h1 => does_bind <| h1.getThread ?_
    dsimp only
    split
    · rename_i short
      exact absurd (List.getElem?_eq_some_iff.mp old_eq).1 (Nat.not_lt.mpr short)
    · exact h1.setThread fun _ h2 _ => h2.typed <| .inside place stack <| by
        rw [ls_eq]
        exact rebuild _ _ (locals_typed.set at_index typed)
  | global_get index =>
    obtain ⟨a, at_index, ⟨⟩⟩ := Option.bind_eq_some_iff.mp type_eq
    cases List.forall₂_nil_right_iff.mp args_typed
    obtain ⟨value, value_eq, typed⟩ := valid.globals.lookup at_index
    exact does_bind <| at_state.getModule found <| does_bind <| does_orInvalid value_eq <|
      at_state.push fun _ h => done_one rfl typed h
  | global_set index =>
    obtain ⟨a, at_index, ⟨⟩⟩ := Option.bind_eq_some_iff.mp type_eq
    obtain ⟨value, rfl, typed⟩ := args_typed.one
    obtain ⟨old, old_eq, -⟩ := valid.globals.lookup at_index
    refine does_bind <| at_state.pop fun _ h1 => does_bind <| h1.getModule found ?_
    dsimp only
    split
    · rename_i short
      exact absurd (List.getElem?_eq_some_iff.mp old_eq).1 (Nat.not_lt.mpr short)
    · exact h1.setModule types_eq { valid with globals := valid.globals.set at_index typed }
        fun _ h2 => done_nil rfl h2
  | load operation offset =>
    cases type_eq
    obtain ⟨base, rfl, typed⟩ := args_typed.one
    exact does_bind <| at_state.popInteger (width := .w32) typed fun _ _ h1 =>
      does_bind <| h1.getModule found <| does_bind <| h1.orFail fun _ _ =>
        h1.push fun _ h2 => done_one rfl (operation.value_typed _) h2
  | store operation offset =>
    cases type_eq
    obtain ⟨value, base, rfl, typed, base_typed⟩ := args_typed.two
    obtain ⟨bytes, bytes_eq⟩ := operation.bytes_typed typed
    exact does_bind <| at_state.pop fun _ h1 => does_bind <| does_orInvalid bytes_eq <|
      does_bind <| h1.popInteger (width := .w32) base_typed fun _ _ h2 =>
      does_bind <| h2.getModule found <| does_bind <| h2.orFail fun memory _ =>
      h2.setModule types_eq (valid.setMemory memory) fun _ h3 => done_nil rfl h3
  | memory_size =>
    cases type_eq
    cases List.forall₂_nil_right_iff.mp args_typed
    exact does_bind <| at_state.getModule found <| at_state.push fun _ h =>
      done_one rfl (.inl rfl) h
  | memory_grow =>
    cases type_eq
    obtain ⟨added, rfl, typed⟩ := args_typed.one
    refine does_bind <| at_state.popInteger (width := .w32) typed fun _ _ h1 =>
      does_bind <| h1.getModule found ?_
    dsimp only
    split
    · exact does_bind <| h1.setModule types_eq (valid.setMemory _) fun _ h2 =>
        h2.push fun _ h3 => done_one rfl (.inl rfl) h3
    · exact h1.push fun _ h2 => done_one rfl (.inl rfl) h2
  | i32_const x | i64_const x | f32_const x | f64_const x =>
    cases type_eq
    cases List.forall₂_nil_right_iff.mp args_typed
    exact at_state.push fun _ h => done_one rfl (.inl rfl) h
  | eqz width =>
    cases type_eq
    obtain ⟨x, rfl, typed⟩ := args_typed.one
    exact does_bind <| at_state.popInteger typed fun _ _ h1 =>
      h1.push fun _ h2 => done_one rfl (.inl rfl) h2
  | compare width operation =>
    cases type_eq
    obtain ⟨b, a, rfl, b_typed, a_typed⟩ := args_typed.two
    exact does_bind <| at_state.popInteger b_typed fun _ _ h1 =>
      does_bind <| h1.popInteger a_typed fun _ _ h2 =>
        h2.push fun _ h3 => done_one rfl (.inl rfl) h3
  | count width operation =>
    cases type_eq
    obtain ⟨x, rfl, typed⟩ := args_typed.one
    exact does_bind <| at_state.popInteger typed fun _ _ h1 =>
      h1.pushInteger fun _ _ typed h2 => done_one rfl typed h2
  | compute width operation =>
    cases type_eq
    obtain ⟨b, a, rfl, b_typed, a_typed⟩ := args_typed.two
    exact does_bind <| at_state.popInteger b_typed fun _ _ h1 =>
      does_bind <| h1.popInteger a_typed fun _ _ h2 => does_bind <| h2.orFail fun _ _ =>
        h2.pushInteger fun _ _ typed h3 => done_one rfl typed h3
  | convert operation =>
    cases type_eq
    obtain ⟨x, rfl, typed⟩ := args_typed.one
    obtain ⟨y, y_eq, typed⟩ := operation.apply_typed typed
    exact does_bind <| at_state.pop fun _ h1 => does_bind <| does_orInvalid y_eq <|
      h1.push fun _ h2 => done_one rfl typed h2
  | cross_module_call number function =>
    obtain ⟨called, called_eq, type_eq'⟩ := Option.bind_eq_some_iff.mp type_eq
    clear type_eq
    obtain ⟨callee, callee_eq, type_eq⟩ := Option.bind_eq_some_iff.mp type_eq'
    clear type_eq'
    split at type_eq <;> cases type_eq
    rename_i conditions
    obtain ⟨empty, needs⟩ := conditions
    rw [empty] at place
    exact does_bind <| does_get <| does_bind <| at_state.getModule found <|
      does_bind <| at_state.pushCall fun _ h1 => h1.goTo fun _ h2 _ => h2.entered
        (Certificate.function_eq (pc := ⟨number, function, 0⟩) called_eq callee_eq)
        (needs.imp valid.internalsOffset.trans fun count =>
          ⟨types, types_eq, valid.internalsOffset.symm, count⟩)
        args_typed place outer
  | cross_module_forward number function =>
    obtain ⟨called, called_eq, type_eq'⟩ := Option.bind_eq_some_iff.mp type_eq
    clear type_eq
    obtain ⟨callee, callee_eq, type_eq⟩ := Option.bind_eq_some_iff.mp type_eq'
    clear type_eq'
    unfold Context.callForCaller at type_eq
    split at type_eq <;> cases type_eq
    rename_i conditions
    obtain ⟨frame, empty, needs⟩ := conditions
    obtain ⟨ls, ls_eq⟩ := Option.isSome_iff_exists.mp frame
    rw [empty, ls_eq] at place
    rw [ls_eq] at outer
    exact (at_state.calledForCaller own_eq
      (Certificate.function_eq (pc := ⟨number, function, 0⟩) called_eq callee_eq) needs
      args_typed place outer).mono fun _ _ h _ => h
  | cross_module_internal_call number =>
    obtain ⟨called_type, internal_eq, type_eq⟩ := Option.bind_eq_some_iff.mp type_eq
    split at type_eq <;> cases type_eq
    rename_i empty
    rw [empty] at place
    rw [List.reverse_append] at args_typed
    obtain ⟨_, args, rfl, first, args_typed'⟩ := args_typed.append_inv
    obtain ⟨_, rfl, called_typed⟩ := HaveTypes.one first
    obtain ⟨called, rfl⟩ := called_typed.i32
    unfold Running.Settled at settled
    rw [instruction_eq, active_eq] at settled
    obtain ⟨called_types, called_types_eq, small⟩ := settled
    obtain ⟨target, target_eq, target_valid⟩ :=
      Lift.forall₂_getElem? at_state.program.modules called_types_eq
    obtain ⟨callee, callee_eq, type_eq, none⟩ := target_valid.internals _ small
    cases internal_eq.symm.trans type_eq
    have small := target_valid.internal_lt callee_eq
    exact does_bind <| at_state.popI32 fun _ h1 => does_bind <| does_get <|
      does_bind <| does_orInvalid (h1.modules_eq ▸ target_eq) <| does_bind <| does_get <|
      does_bind <| h1.getModule found <| does_bind <| h1.pc_eq ▸ h1.pushCall fun _ h2 =>
      does_bind <| does_addIndex small <| h2.goTo fun _ h3 _ => h3.entered
        (Certificate.function_eq (pc := ⟨called, _, 0⟩) called_types_eq
          (target_valid.internal_function callee_eq))
        (.inr ⟨types, types_eq, valid.internalsOffset.symm, none ▸ Nat.zero_le _⟩)
        args_typed' place outer
  | caller_module_internal_call number =>
    obtain ⟨called_type, internal_eq, type_eq⟩ := Option.bind_eq_some_iff.mp type_eq
    split at type_eq <;> cases type_eq
    rename_i conditions
    obtain ⟨has_frame, empty, small⟩ := conditions
    obtain ⟨ls, ls_eq⟩ := Option.isSome_iff_exists.mp has_frame
    rw [empty, ls_eq] at place
    rw [ls_eq] at outer
    obtain ⟨frame, others, rfl, -, fits, -⟩ := outer.frame own_eq
    refine does_bind <| does_get <| does_bind <| at_state.getModule found <|
      does_bind <| at_state.pushCall fun _ h1 => does_bind <| h1.getFrame ?_
    dsimp only
    split
    · exact does_bind h1.fail
    · rename_i internals
      obtain ⟨called_types, called_types_eq, offset, count⟩ := fits.resolve_left internals
      obtain ⟨target, target_eq, target_valid⟩ :=
        Lift.forall₂_getElem? at_state.program.modules called_types_eq
      obtain ⟨callee, callee_eq, type_eq, none⟩ :=
        target_valid.internals _ (small.trans_le count)
      cases internal_eq.symm.trans type_eq
      have small := target_valid.internal_lt callee_eq
      have callee_eq := target_valid.internal_function callee_eq
      rw [target_valid.internalsOffset, offset] at small
      rw [target_valid.internalsOffset, offset] at callee_eq
      exact does_bind <| does_addIndex small <| h1.goTo fun _ h2 _ => h2.entered
        (Certificate.function_eq (pc := ⟨frame.callerModule, _, 0⟩) called_types_eq callee_eq)
        (.inr ⟨types, types_eq, valid.internalsOffset.symm, none ▸ Nat.zero_le _⟩)
        args_typed place outer
  | get_global_state_bytes32 =>
    cases type_eq
    obtain ⟨address, index, rfl, address_typed, index_typed⟩ := args_typed.two
    refine does_bind <| at_state.popInteger (width := .w32) address_typed fun _ _ h1 =>
      does_bind <| h1.popInteger (width := .w32) index_typed fun _ _ h2 =>
      does_bind <| does_get ?_
    dsimp only
    split
    all_goals first
      | exact does_bind h2.fail
      | exact does_bind <| does_pure <| does_bind <| h2.getModule found <|
          does_bind <| h2.orFail fun _ _ => does_bind <| h2.orFail fun memory _ =>
          h2.setModule types_eq (valid.setMemory memory) fun _ h3 => done_nil rfl h3
  | set_global_state_bytes32 =>
    cases type_eq
    obtain ⟨address, index, rfl, address_typed, index_typed⟩ := args_typed.two
    refine does_bind <| at_state.popInteger (width := .w32) address_typed fun _ _ h1 =>
      does_bind <| h1.popInteger (width := .w32) index_typed fun _ _ h2 =>
      does_bind <| h2.getModule found <| does_bind <| h2.orFail fun _ _ =>
      does_bind <| does_get ?_
    split
    · exact h2.setGlobalState fun _ h3 => done_nil rfl h3
    · exact h2.setGlobalState fun _ h3 => done_nil rfl h3
    · exact h2.fail
  | get_global_state_u64 =>
    cases type_eq
    obtain ⟨index, rfl, typed⟩ := args_typed.one
    refine does_bind <| at_state.popInteger (width := .w32) typed fun _ _ h1 =>
      does_bind <| does_get ?_
    dsimp only
    split
    · exact h1.push fun _ h2 => done_one rfl (.inl rfl) h2
    · exact h1.push fun _ h2 => done_one rfl (.inl rfl) h2
    · exact h1.fail
  | set_global_state_u64 =>
    cases type_eq
    obtain ⟨value, index, rfl, value_typed, index_typed⟩ := args_typed.two
    refine does_bind <| at_state.popInteger (width := .w64) value_typed fun _ _ h1 =>
      does_bind <| h1.popInteger (width := .w32) index_typed fun _ _ h2 =>
      does_bind <| does_get ?_
    split
    · exact h2.setGlobalState fun _ h3 => done_nil rfl h3
    · exact h2.setGlobalState fun _ h3 => done_nil rfl h3
    · exact h2.fail
  | read_preimage kind =>
    cases type_eq
    obtain ⟨offset, address, rfl, offset_typed, address_typed⟩ := args_typed.two
    obtain ⟨offset, rfl⟩ := offset_typed.i32
    obtain ⟨address, rfl⟩ := address_typed.i32
    unfold Running.Reads at reads
    rw [instruction_eq, active_eq] at reads
    refine does_bind <| at_state.popI32 fun _ h1 => does_bind <| h1.popI32 fun _ h2 => ?_
    dsimp only
    by_cases whole : offset.toNat % 32 = 0
    · rw [ite_eq_right (not_not.mpr whole)]
      refine does_bind <| h2.getModule found <| does_bind <| h2.orFail fun hash hash_eq => ?_
      obtain ⟨content, rfl, admits⟩ := reads whole hash ((word address).trans hash_eq)
      dsimp only
      rw [ite_eq_right (by rw [admits]; exact Bool.noConfusion)]
      exact h2.deliver types_eq found valid fun _ _ _ typed h3 => done_one rfl typed h3
    · rw [ite_eq_left whole]
      exact does_bind h2.fail
  | read_inbox_message inbox =>
    cases type_eq
    obtain ⟨_, _, rfl, first, others⟩ := HaveTypes.append_inv (first := [.i32]) args_typed
    obtain ⟨_, rfl, offset_typed⟩ := first.one
    obtain ⟨address, index, rfl, address_typed, index_typed⟩ := others.two
    obtain ⟨offset, rfl⟩ := offset_typed.i32
    obtain ⟨address, rfl⟩ := address_typed.i32
    obtain ⟨index, rfl⟩ := index_typed.i64
    unfold Running.Reads at reads
    rw [instruction_eq, active_eq] at reads
    refine does_bind <| at_state.popI32 fun _ h1 => does_bind <| h1.popI32 fun _ h2 =>
      does_bind <| h2.popI64 fun _ h3 => ?_
    dsimp only
    split
    · exact does_bind h3.fail
    · rename_i allowed
      refine does_bind <| h3.getModule found <| does_bind <| h3.orFail fun hash hash_eq => ?_
      obtain ⟨content, rfl, long, accepted⟩ := reads allowed
        (Option.isSome_iff_exists.mpr ⟨hash, (word address).trans hash_eq⟩)
      dsimp only
      rw [ite_eq_right (by rintro (h | h) <;> exact h rfl), ite_eq_right (Nat.not_lt.mpr long),
        ite_eq_right (not_not.mpr accepted)]
      exact h3.deliver types_eq found valid fun _ _ _ typed h4 => done_one rfl typed h4
  | unlink_module =>
    refine does_bind <| does_get <| does_set fun continues => ?_
    unfold Running.Continues at continues
    rw [instruction_eq] at continues
    exact continues.elim
  | new_cothread =>
    cases type_eq
    cases List.forall₂_nil_right_iff.mp args_typed
    refine does_bind <| does_get ?_
    dsimp only
    split
    · exact does_bind at_state.fail
    · rename_i main
      exact does_set <| done_nil rfl <| at_state.withCothreads
        (Option.not_isSome_iff_eq_none.mp main)
  | pop_cothread =>
    cases type_eq
    cases List.forall₂_nil_right_iff.mp args_typed
    refine does_bind <| does_get ?_
    dsimp only
    split
    · exact does_bind at_state.fail
    · rename_i main
      exact does_set <| done_nil rfl <| at_state.withCothreads
        (Option.not_isSome_iff_eq_none.mp (not_or.mp main).1)
  | link_module => exact absurd rfl not_link
  | unreachable | «return» | drop | select | init_frame | jump | jump_if | move_to_internal
  | move_from_internal | dup | halt_and_set_finished | switch_thread => cases type_eq

/--
Adding a module has a result. The machine that it leaves agrees with the certificate that the
condition names.
-/
theorem Instruction.does_link {setting : Setting} {supply : Supply} {next : Certificate}
    {module : Module} {address : BitVec 32} {values : List Value} {type : ThreadType}
    (at_state : At certificate { state with pc := state.following } state.modules state.following
      ⟨.i32 address :: values, frames⟩ state.internalStack)
    (instruction_eq : state.instruction = some .link_module)
    (active_eq : state.active = ⟨.i32 address :: values, frames⟩)
    (reads : state.Reads setting supply) (settled : state.Settled certificate)
    (found : state.modules[state.pc.module.toNat]? = some module)
    (place : certificate.typeAt state.following = some type)
    (stack : StartWith state.internalStack type.internal)
    (holds : ∀ x, certificate.Holds state.following type.values type.locals frames
      (.i32 x :: values)) :
    ∃ failing, (state.Continues certificate next supply → failing = next) ∧
      Does failing (Instruction.link_module.execute setting supply)
        { state with pc := state.following } fun _ after =>
          state.Continues certificate next supply → (Machine.running after).Typed next := by
  have word : state.word address = module.memory.readWord address.toNat := by
    unfold Running.word
    rw [found]
    rfl
  unfold Running.Reads at reads
  unfold Running.Settled at settled
  unfold Running.Continues
  rw [instruction_eq, active_eq] at reads settled ⊢
  dsimp only at reads settled ⊢
  rw [word] at reads ⊢
  cases hash_eq : module.memory.readWord address.toNat with
  | none =>
    refine ⟨certificate, Eq.symm, does_bind <| at_state.popI32 fun after h1 =>
      does_bind <| h1.getModule found <| does_bind ?_⟩
    rw [hash_eq]
    exact h1.fail
  | some hash =>
    obtain ⟨linked, rfl, commitment⟩ := reads hash hash_eq
    refine ⟨next, fun _ => rfl, does_bind <| at_state.popI32 fun after h1 =>
      does_bind <| h1.getModule found <| does_bind ?_⟩
    rw [hash_eq]
    refine does_pure ?_
    dsimp only
    rw [ite_eq_right (not_not.mpr commitment)]
    refine does_bind <| does_get ?_
    rw [ite_eq_right (h1.modules_eq ▸ Nat.not_le.mpr settled)]
    refine does_bind <| does_set ?_
    by_cases continues : ∃ added, next = certificate.link added ∧
      ∀ other, Supply.module linked = .module other → added.Valid next other
    · obtain ⟨added, rfl, valid⟩ := continues
      have h2 : At (certificate.link added)
          { after with modules := after.modules ++ [linked] } (state.modules ++ [linked])
          state.following ⟨values, frames⟩ state.internalStack :=
        ⟨h1.program.link (valid linked rfl), congrArg (· ++ [linked]) h1.modules_eq, h1.pc_eq,
          h1.thread_eq, h1.internal_eq, fun place h =>
            ⟨(h1.recovery place h).1, (h1.recovery place h).2.link⟩⟩
      exact h2.push fun _ h3 _ => h3.typed <|
        .inside (Certificate.link_typeAt place) stack (holds _).link
    · exact does_push fun _ h => absurd h continues

end Blanc.Nitro
