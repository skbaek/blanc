import Blanc.Nitro.Wavm.Step

/-!
# Valid programs and typed machines

`Machine.next` gives nothing where a value has the wrong type, a stack is empty, or a number names
something that is not there. This file says which programs are valid and which machines are typed.
A valid program starts in a typed machine, a typed machine has a next one, and that one is typed
(`Setting.Reaches.typed`).

This is the validation of the WebAssembly specification, for code that is flat: WAVM has jumps and
no blocks. So the types that validation finds are written down for each instruction, in a
`Certificate`, and a program is valid with a certificate if every instruction agrees with it.
Whether a program is valid with a given certificate can be decided. `ValidExample.lean` does this
for a program that is written by hand in the shapes of Nitro's compiler. Nothing here shows that the
program that Nitro uses for its disputes has a certificate.

## Instructions that a certificate does not settle

Nitro's own library code uses six instructions whose effect depends on numbers and threads that only
the running machine knows.

* `cross_module_internal_call` calls into a module that it pops. `Running.Settled` asks that the
  popped number is that of a module that has the internal function.
* `link_module` needs room for one more module, and the module must be valid.
* `unlink_module` always has a next machine. That machine is not shown to be typed, since code that
  stays can call into the module that goes.
* `switch_thread` always has a next machine. That machine goes on in another thread, and it is typed
  if that thread is typed at the instruction after this one. The certificate has a type for that
  instruction, which validity does not compare with what stands before the switch.
* `new_cothread` and `pop_cothread` need nothing. A thread that is not running is not typed here,
  apart from the main thread, which goes on when a cothread fails.
-/

namespace Blanc.Nitro

open Jaune

/-! ## Certificates -/

/--
What an instruction finds in the thread that runs it.
-/
structure ThreadType where
  /-- The types of the values that the function has on the value stack, the top first. The values of
  the functions that called it lie below these. -/
  values : List ValueType
  /-- The types of the first values on the internal stack, the top first. -/
  internal : List ValueType
  /-- The types of the first local variables, or nothing if the thread has no frame. It has none in
  the code that a new cothread starts with. -/
  locals : Option (List ValueType)
  deriving DecidableEq

/--
The types in a function.
-/
structure FunctionCertificate where
  /-- The type of the function. -/
  type : FunctionType
  /-- How many internal functions the module that calls this function must have. This is zero for a
  function that calls no internal function of its caller's module. -/
  callerInternals : Nat
  /-- What each instruction finds. There is nothing here for the first instruction, which only a
  call comes to, and for an instruction that is never reached. -/
  code : List (Option ThreadType)

/--
The types in a module.
-/
structure ModuleCertificate where
  /-- The types of the global variables. -/
  globals : List ValueType
  /-- The types in each function. -/
  functions : List FunctionCertificate
  /-- The number of the first internal function, or zero if the module has none. -/
  internalsOffset : Index
  /-- How many internal functions the module has. -/
  internalCount : Nat

/--
The types in a program.
-/
structure Certificate where
  /-- The types in each module. -/
  modules : List ModuleCertificate
  /-- The types of the internal functions, by their numbers. They are the same in every module that
  has these functions. -/
  internals : List FunctionType

/--
The types in a program with one more module.
-/
def Certificate.link (certificate : Certificate) (added : ModuleCertificate) : Certificate :=
  { certificate with modules := certificate.modules ++ [added] }

/--
The types in the function that a place belongs to.
-/
def Certificate.function (certificate : Certificate) (pc : ProgramCounter) :
    Option FunctionCertificate := do
  let module ← certificate.modules[pc.module.toNat]?
  module.functions[pc.function.toNat]?

/--
What the instruction at a place finds.
-/
def Certificate.typeAt (certificate : Certificate) (pc : ProgramCounter) : Option ThreadType := do
  let function ← certificate.function pc
  (← function.code[pc.instruction.toNat]?)

/-! ## Types of values -/

/--
Whether a value has a type. The reference to nothing also has the types of the other references.
-/
def Value.HasType (value : Value) (type : ValueType) : Prop :=
  value.type = type ∨ value = .refNull ∧ (type = .funcRef ∨ type = .internalRef)

/--
Whether values have these types, one for each.
-/
def HaveTypes (values : List Value) (types : List ValueType) : Prop :=
  List.Forall₂ Value.HasType values types

/--
Whether the first values of a list have these types. There may be more values.
-/
def StartWith (values : List Value) (types : List ValueType) : Prop :=
  HaveTypes (values.take types.length) types

/-! ## Types of instructions -/

/--
What the type of an instruction depends on.
-/
structure Context where
  /-- The types in the program. -/
  program : Certificate
  /-- The types in the module. -/
  module : ModuleCertificate
  /-- The types in the function. -/
  function : FunctionCertificate
  /-- The tables of the module. -/
  tables : List Table

/--
The type of the integers of a width.
-/
def Width.type : Width → ValueType
  -- The narrow integers.
  | .w32 => .i32
  -- The wide integers.
  | .w64 => .i64

/--
The type of the value that a read of memory gives.
-/
def Load.type : Load → ValueType
  | .i32_load | .i32_load8_s | .i32_load8_u | .i32_load16_s | .i32_load16_u => .i32
  | .i64_load | .i64_load8_s | .i64_load8_u | .i64_load16_s | .i64_load16_u | .i64_load32_s
  | .i64_load32_u => .i64
  | .f32_load => .f32
  | .f64_load => .f64

/--
The type of the value that is written to memory.
-/
def Store.type : Store → ValueType
  | .i32_store | .i32_store8 | .i32_store16 => .i32
  | .i64_store | .i64_store8 | .i64_store16 | .i64_store32 => .i64
  | .f32_store => .f32
  | .f64_store => .f64

/--
The type of the value that is converted.
-/
def Conversion.source : Conversion → ValueType
  | .i64_extend_i32_s | .i64_extend_i32_u | .f32_reinterpret_i32 | .i32_extend8_s
  | .i32_extend16_s => .i32
  | .i32_wrap_i64 | .f64_reinterpret_i64 | .i64_extend8_s | .i64_extend16_s
  | .i64_extend32_s => .i64
  | .i32_reinterpret_f32 => .f32
  | .i64_reinterpret_f64 => .f64

/--
The type of the converted value.
-/
def Conversion.target : Conversion → ValueType
  | .i32_wrap_i64 | .i32_reinterpret_f32 | .i32_extend8_s | .i32_extend16_s => .i32
  | .i64_extend_i32_s | .i64_extend_i32_u | .i64_reinterpret_f64 | .i64_extend8_s
  | .i64_extend16_s | .i64_extend32_s => .i64
  | .f32_reinterpret_i32 => .f32
  | .f64_reinterpret_i64 => .f64

/--
The types in the function that an entry of a table refers to, or nothing if there is none.
-/
def TableElement.callee (element : TableElement) (module : ModuleCertificate) :
    Option FunctionCertificate :=
  match element.value with
  -- The function has this number in the module of the table.
  | .funcRef function => module.functions[function.toNat]?
  -- The entry is empty, or it is not a function.
  | _ => none

/--
The type of a call that gives the called function the same caller as this function has.
-/
def Context.callForCaller (context : Context) (before : ThreadType) (callee : FunctionCertificate) :
    Option FunctionType :=
  -- The caller is read from the frame. The called function finds nothing of this one on the
  -- internal stack, and it needs no internal function that this one does not need.
  if before.locals.isSome ∧ before.internal = [] ∧
      callee.callerInternals ≤ context.function.callerInternals then some callee.type
  else none

/--
The type of an instruction that does no more to the stacks than to replace the values it takes by
the values it gives, and that goes on with the instruction after it, for a call when the called
function returns. There is nothing here for other instructions, and where the program is not valid.
-/
def Instruction.type (context : Context) (before : ThreadType) : Instruction → Option FunctionType
  -- These take and give nothing.
  | .nop | .unlink_module | .new_cothread | .pop_cothread => some ⟨[], []⟩
  -- The function called is in the same module.
  | .call function => do
    context.callForCaller before (← context.module.functions[function.toNat]?)
  -- The number of the entry lies above the arguments. The conditions are those of the other calls,
  -- for every function in the table.
  | .call_indirect number type => do
    let table ← context.tables[number.toNat]?
    if before.locals.isSome ∧ before.internal = [] ∧ ∀ element ∈ table.elements,
        ∀ callee ∈ element.callee context.module,
          callee.callerInternals ≤ context.function.callerInternals then
      some ⟨type.inputs ++ [.i32], type.outputs⟩
    else none
  -- The variable must be there.
  | .local_get index => do some ⟨[], [← (← before.locals)[index.toNat]?]⟩
  | .local_set index => do some ⟨[← (← before.locals)[index.toNat]?], []⟩
  | .global_get index => do some ⟨[], [← context.module.globals[index.toNat]?]⟩
  | .global_set index => do some ⟨[← context.module.globals[index.toNat]?], []⟩
  -- The address lies below the value to write.
  | .load operation _ => some ⟨[.i32], [operation.type]⟩
  | .store operation _ => some ⟨[.i32, operation.type], []⟩
  -- Sizes are counted in pages.
  | .memory_size => some ⟨[], [.i32]⟩
  | .memory_grow => some ⟨[.i32], [.i32]⟩
  -- Constants.
  | .i32_const _ => some ⟨[], [.i32]⟩
  | .i64_const _ => some ⟨[], [.i64]⟩
  | .f32_const _ => some ⟨[], [.f32]⟩
  | .f64_const _ => some ⟨[], [.f64]⟩
  -- Operations on numbers. The answer to a question is a 32-bit integer.
  | .eqz width => some ⟨[width.type], [.i32]⟩
  | .compare width _ => some ⟨[width.type, width.type], [.i32]⟩
  | .count width _ => some ⟨[width.type], [width.type]⟩
  | .compute width _ => some ⟨[width.type, width.type], [width.type]⟩
  | .convert operation => some ⟨[operation.source], [operation.target]⟩
  -- This module is the caller, so it must have the internal functions that the called one needs. A
  -- module without any will do too, since then a call of such a function fails.
  | .cross_module_call number function => do
    let module ← context.program.modules[number.toNat]?
    let callee ← module.functions[function.toNat]?
    if before.internal = [] ∧ (context.module.internalsOffset = 0 ∨
        callee.callerInternals ≤ context.module.internalCount) then some callee.type
    else none
  -- The caller of this function is the caller.
  | .cross_module_forward number function => do
    let module ← context.program.modules[number.toNat]?
    context.callForCaller before (← module.functions[function.toNat]?)
  -- The number of the module lies above the arguments.
  | .cross_module_internal_call number => do
    let type ← context.program.internals[number.toNat]?
    if before.internal = [] then some ⟨type.inputs ++ [.i32], type.outputs⟩ else none
  -- The function must say that it needs this internal function of its caller's module.
  | .caller_module_internal_call number => do
    let type ← context.program.internals[number.toNat]?
    if before.locals.isSome ∧ before.internal = [] ∧
        number.toNat < context.function.callerInternals then some type
    else none
  -- The number of the word or position comes first, then the address or the new value.
  | .get_global_state_bytes32 | .set_global_state_bytes32 => some ⟨[.i32, .i32], []⟩
  | .get_global_state_u64 => some ⟨[.i32], [.i64]⟩
  | .set_global_state_u64 => some ⟨[.i32, .i64], []⟩
  -- The address of the hash and the offset. The result is how many bytes were read.
  | .read_preimage _ => some ⟨[.i32, .i32], [.i32]⟩
  -- The number of the message, the address and the offset. The result is the same.
  | .read_inbox_message _ => some ⟨[.i64, .i32, .i32], [.i32]⟩
  -- The address of the commitment. The result is the number of the new module.
  | .link_module => some ⟨[.i32], [.i32]⟩
  -- The other instructions.
  | _ => none

/--
What a thread has after an instruction of type `type`, or nothing if it does not have the values
that the instruction takes. The first argument lies deepest.
-/
def ThreadType.apply (before : ThreadType) (type : FunctionType) : Option ThreadType :=
  if type.inputs.reverse <+: before.values then
    some { before with values := type.outputs.reverse ++ before.values.drop type.inputs.length }
  else none

/--
Every instruction that can come after instruction number `number` of a function, with what it finds,
or nothing if the program is not valid. What a called function finds is not listed here.
-/
def Instruction.next (context : Context) (number : Nat) (before : ThreadType) :
    Instruction → Option (List (Nat × ThreadType))
  -- Nothing comes after these.
  | .unreachable | .halt_and_set_finished => some []
  -- The function has a frame, and it leaves its results and nothing else.
  | .return =>
    if before.locals.isSome ∧ before.values = context.function.type.outputs.reverse then some []
    else none
  -- Any value will do.
  | .drop =>
    match before.values with
    | _ :: rest => some [(number + 1, { before with values := rest })]
    | [] => none
  -- The two values to choose from have the same type.
  | .select =>
    match before.values with
    | .i32 :: upper :: lower :: rest =>
      if upper = lower then some [(number + 1, { before with values := lower :: rest })] else none
    | _ => none
  | .dup =>
    match before.values with
    | top :: rest => some [(number + 1, { before with values := top :: top :: rest })]
    | [] => none
  -- Move the type from one stack to the other.
  | .move_to_internal =>
    match before.values with
    | top :: rest =>
      some [(number + 1, { before with values := rest, internal := top :: before.internal })]
    | [] => none
  | .move_from_internal =>
    match before.internal with
    | top :: rest =>
      some [(number + 1, { before with values := top :: before.values, internal := rest })]
    | [] => none
  | .jump target => some [(target.toNat, before)]
  -- Both ways are possible.
  | .jump_if target =>
    match before.values with
    | .i32 :: rest =>
      some [(target.toNat, { before with values := rest }),
        (number + 1, { before with values := rest })]
    | _ => none
  -- This is only the first instruction of a function (`FunctionCertificate.Valid`).
  | .init_frame _ => none
  -- When the cothread fails, the main thread goes on `offset` instructions from here with what it
  -- has now. Nothing is known of the internal stack then. The next instruction runs in another
  -- thread, so it is not listed: its type in the certificate is only a claim, which nothing here
  -- checks. `Running.Continues` asks that the thread that goes on agrees with it.
  | .switch_thread offset =>
    if offset = 0 then some []
    else some [(number + offset.toNat, { before with internal := [] })]
  -- The instructions with a type.
  | instruction => do
    let after ← before.apply (← instruction.type context before)
    some [(number + 1, after)]

/-! ## Valid programs -/

/--
The types of the local variables of a function that starts with this instruction, or nothing if no
function does.
-/
def Instruction.frameTypes : Instruction → Option (List ValueType)
  | .init_frame locals => some locals
  | _ => none

/--
A function that agrees with its certificate.
-/
structure FunctionCertificate.Valid (program : Certificate) (module : ModuleCertificate)
    (tables : List Table) (function : FunctionCertificate) (code : Function) : Prop where
  /-- The number of every instruction has 32 bits. -/
  short : code.length < 2 ^ 32
  /-- The certificate has an entry for each instruction. -/
  length : function.code.length = code.length
  /-- The first instruction enters the function. A call leaves three values above the arguments, and
  this instruction takes them. The next one finds the arguments, the last on top. No instruction
  comes back to the first, as the certificate has no type for it. -/
  entry : ∃ locals ∈ code.head?.bind Instruction.frameTypes, function.code.take 2 =
    [none, some ⟨function.type.inputs.reverse, [], some locals⟩]
  /-- Every instruction that is reached finds what it needs, and leaves to each one that can come
  next what that one finds. -/
  steps : ∀ number < code.length, ∀ instruction ∈ code[number]?,
    ∀ before ∈ function.code[number]?.join,
      ∃ after ∈ instruction.next ⟨program, module, function, tables⟩ number before,
        ∀ place ∈ after, function.code[place.1]? = some (some place.2)

/--
A module that agrees with its certificate.
-/
structure ModuleCertificate.Valid (program : Certificate) (certificate : ModuleCertificate)
    (module : Module) : Prop where
  /-- The global variables have their types. -/
  globals : HaveTypes module.globals certificate.globals
  /-- Every function is valid. -/
  functions : List.Forall₂ (FunctionCertificate.Valid program certificate module.tables)
    certificate.functions module.functions
  /-- Every entry of a table is empty, or a function of the type that the entry states. -/
  tables : ∀ table ∈ module.tables, ∀ element ∈ table.elements, element.value = .refNull ∨
    ∃ callee ∈ element.callee certificate, callee.type = element.type
  /-- The internal functions start at the number that the certificate says. -/
  internalsOffset : module.internalsOffset = certificate.internalsOffset
  /-- They are there, and they have the types that their numbers have in the program. They need no
  internal function of their caller's module. -/
  internals : ∀ number < certificate.internalCount,
    ∃ callee ∈ certificate.functions[certificate.internalsOffset.toNat + number]?,
      program.internals[number]? = some callee.type ∧ callee.callerInternals = 0
  /-- The number of every function has 32 bits. -/
  functionCount : module.functions.length < 2 ^ 32

/--
A program that agrees with its certificate.
-/
structure Certificate.Valid (certificate : Certificate) (program : List Module) : Prop where
  /-- Every module is valid. -/
  modules : List.Forall₂ (ModuleCertificate.Valid certificate) certificate.modules program
  /-- The program starts with the first function of the first module, which takes no arguments. -/
  start : ∃ function ∈ certificate.function ⟨0, 0, 0⟩, function.type.inputs = []

/-! ## Typed machines -/

/--
Whether what a frame says of the caller is right for the function that was called. A module without
internal functions has zero there, and then a call of one fails.
-/
def FunctionCertificate.CallerFits (function : FunctionCertificate) (certificate : Certificate)
    (frame : Frame) : Prop :=
  frame.callerModuleInternals = 0 ∨
    ∃ module ∈ certificate.modules[frame.callerModule.toNat]?,
      module.internalsOffset = frame.callerModuleInternals ∧
        function.callerInternals ≤ module.internalCount

/--
A thread, given by its frames and its values, that is in the function of `pc` and there has values
and local variables of these types. Below them it has what each function that waits for a call finds
when the call returns.
-/
inductive Certificate.Holds (certificate : Certificate) : (pc : ProgramCounter) →
    (types : List ValueType) → (locals : Option (List ValueType)) → List Frame → List Value → Prop
  /-- The thread has no frame. -/
  | bare {pc : ProgramCounter} {types : List ValueType} {values : List Value}
      -- The values are all that there is.
      (values_typed : HaveTypes values types) : certificate.Holds pc types none [] values
  /-- The function has nowhere to return to. -/
  | outermost {pc : ProgramCounter} {types locals : List ValueType} {values : List Value}
      {function : FunctionCertificate} {frame : Frame}
      -- This is the function.
      (function_eq : certificate.function pc = some function)
      -- Its frame has the local variables and the right caller.
      (locals_typed : StartWith frame.locals locals)
      (caller_fits : function.CallerFits certificate frame)
      -- The frame names no place to return to.
      (returnTo_eq : frame.returnTo = .refNull)
      -- The values are all that there is.
      (values_typed : HaveTypes values types) :
      certificate.Holds pc types (some locals) [frame] values
  /-- The function returns to a place. -/
  | called {pc place : ProgramCounter} {types locals waiting : List ValueType}
      {callerLocals : Option (List ValueType)} {values below : List Value}
      {function : FunctionCertificate} {frame : Frame} {outer : List Frame}
      -- This is the function.
      (function_eq : certificate.function pc = some function)
      -- Its frame has the local variables and the right caller.
      (locals_typed : StartWith frame.locals locals)
      (caller_fits : function.CallerFits certificate frame)
      -- The frame names the place.
      (returnTo_eq : frame.returnTo = .internalRef place)
      -- The values of the function lie on top.
      (values_typed : HaveTypes values types)
      -- The instruction at that place finds the results above what waits there.
      (place_type : certificate.typeAt place =
        some ⟨function.type.outputs.reverse ++ waiting, [], callerLocals⟩)
      -- What waits there is in the rest of the thread.
      (outer_holds : certificate.Holds place waiting callerLocals outer below) :
      certificate.Holds pc types (some locals) (frame :: outer) (values ++ below)

/--
A thread that can go on at a place, where the internal stack is `internal`.
-/
inductive Certificate.ThreadTyped (certificate : Certificate) (pc : ProgramCounter)
    (internal : List Value) : Thread → Prop
  /-- A function was called, and it is about to make its frame. The three values of the call lie
  above the arguments. With the frame that they make, the thread holds what the function finds. -/
  | entering {function : FunctionCertificate} {internals caller : Index} {returnTo : Value}
      {values : List Value} {frames : List Frame}
      -- The place is the first instruction of this function.
      (function_eq : certificate.function pc = some function)
      (first : pc.instruction = 0)
      -- The arguments lie on top, the last argument first.
      (holds : certificate.Holds pc function.type.inputs.reverse (some [])
        (⟨returnTo, [], caller, internals⟩ :: frames) values) :
      certificate.ThreadTyped pc internal
        ⟨.i32 internals :: .i32 caller :: returnTo :: values, frames⟩
  /-- The thread is inside a function and has what the instruction finds. -/
  | inside {type : ThreadType} {thread : Thread}
      -- This is what the instruction finds.
      (type_eq : certificate.typeAt pc = some type)
      -- The internal stack has it.
      (internal_typed : StartWith internal type.internal)
      -- The thread has it.
      (holds : certificate.Holds pc type.values type.locals thread.frames thread.values) :
      certificate.ThreadTyped pc internal thread

/--
A running machine that agrees with a certificate.
-/
structure Running.Typed (certificate : Certificate) (state : Running) : Prop where
  /-- The modules are valid as they are now. -/
  program : certificate.Valid state.modules
  /-- The running thread can go on. -/
  thread : certificate.ThreadTyped state.pc state.internalStack state.active
  /-- While a cothread runs, there is one, and the main thread can go on at the place where it does
  if the cothread fails, whatever the internal stack is then. -/
  recovery : ∀ place ∈ state.recovery,
    state.cothreads ≠ [] ∧ certificate.ThreadTyped place [] state.main

/--
A machine that agrees with a certificate, if it is running.
-/
def Machine.Typed (certificate : Certificate) : Machine → Prop
  | .running state => state.Typed certificate
  -- A machine that has stopped has no program.
  | .finished _ | .errored _ => True

/-! ## What a step reads -/

/--
The place of the instruction after the next one.
-/
def Running.following (state : Running) : ProgramCounter :=
  { state.pc with instruction := state.pc.instruction + 1 }

/--
The 32-byte word at an address in the memory of the running module, or nothing if there is none.
-/
def Running.word (state : Running) (address : BitVec 32) : Option Bytes := do
  let module ← state.modules[state.pc.module.toNat]?
  module.memory.readWord address.toNat

/--
Whether a supply is what the next step reads. A step that fails before it reads takes any supply,
and so does one that reads nothing.
-/
def Running.Reads (setting : Setting) (supply : Supply) (state : Running) : Prop :=
  match state.instruction, state.active.values with
  -- The preimage of the hash at the address.
  | some (.read_preimage kind), .i32 offset :: .i32 address :: _ =>
    offset.toNat % 32 = 0 → ∀ hash ∈ state.word address,
      ∃ content, supply = .preimage content ∧ kind.admits setting hash content
  -- The message with the popped number, as the Bridge accepted it.
  | some (.read_inbox_message inbox), .i32 _ :: .i32 address :: .i64 index :: _ =>
    ¬(inbox = .sequencer ∧ setting.maxInboxMessagesRead.toNat ≤ index.toNat) →
      (state.word address).isSome →
        ∃ content, supply = .message inbox index content ∧ inbox.headerSize ≤ content.length ∧
          (supply.commitment setting).bytes = (setting.accumulator inbox index.toNat).toBytes
  -- The module whose commitment is at the address.
  | some .link_module, .i32 address :: _ =>
    ∀ hash ∈ state.word address,
      ∃ linked, supply = .module linked ∧ (supply.commitment setting).bytes = hash
  -- Any other step reads nothing.
  | _, _ => True

/-! ## The conditions for the six instructions -/

/--
What the next step needs of the machine beyond its types. Only two instructions need anything.
-/
def Running.Settled (certificate : Certificate) (state : Running) : Prop :=
  match state.instruction, state.active.values with
  -- The popped number is that of a module that has the internal function.
  | some (.cross_module_internal_call number), .i32 called :: _ =>
    ∃ module ∈ certificate.modules[called.toNat]?, number.toNat < module.internalCount
  -- The number of the new module has 32 bits.
  | some .link_module, _ => state.modules.length < 2 ^ 32
  | _, _ => True

/--
What the next step needs for the machine that it leaves to agree with the certificate `next`. That
is the same certificate, but for a step that adds a module. Only three instructions need more.
-/
def Running.Continues (certificate next : Certificate) (supply : Supply) (state : Running) : Prop :=
  match state.instruction, state.active.values with
  -- The module that is added is valid as the last module of the program. The step fails and adds
  -- nothing if there is no commitment at the address.
  | some .link_module, .i32 address :: _ =>
    if (state.word address).isNone then next = certificate
    else ∃ added, next = certificate.link added ∧
      ∀ linked, supply = .module linked → added.Valid next linked
  -- Nothing is shown here.
  | some .unlink_module, _ => False
  -- The thread that goes on, the main thread or the newest cothread, can do so at the instruction
  -- after the switch.
  | some (.switch_thread offset), _ =>
    next = certificate ∧ certificate.ThreadTyped state.following state.internalStack
      (if offset = 0 then state.main else state.cothreads.headD state.main)
  | _, _ => next = certificate

/-! ## All the machines of a dispute -/

/--
Whether a supply is what the next step of a machine reads.
-/
def Machine.Reads (setting : Setting) (supply : Supply) : Machine → Prop
  | .running state => state.Reads setting supply
  -- A machine that has stopped reads nothing.
  | .finished _ | .errored _ => True

/--
What the next step of a machine needs beyond its types.
-/
def Machine.Settled (certificate : Certificate) : Machine → Prop
  | .running state => state.Settled certificate
  -- A machine that has stopped needs nothing.
  | .finished _ | .errored _ => True

/--
What the next step of a machine needs for the machine that it leaves to agree with the certificate
`next`, where `initial` is the certificate of the program that the dispute starts with.
-/
def Machine.Continues (initial certificate next : Certificate) (supply : Supply) : Machine → Prop
  | .running state => state.Continues certificate next supply
  -- A machine that has stopped can only start the program again.
  | .finished _ | .errored _ => next = initial

/--
A machine that a dispute comes to before step number `step`, by steps that read what they are
supplied with and meet the conditions of the six instructions. It comes with its certificate.
-/
inductive Setting.Reaches (setting : Setting) (initial : Certificate) :
    (step : Nat) → Certificate → Machine → Prop
  /-- The dispute starts with the program. -/
  | start (globalState : GlobalState) :
      setting.Reaches initial 0 initial (setting.start globalState)
  /-- The dispute starts with a machine that has finished, which starts the program again. -/
  | finished (globalState : GlobalState) : setting.Reaches initial 0 initial (.finished globalState)
  /-- The dispute goes on by one step. -/
  | step {step : Nat} {certificate next : Certificate} {machine after : Machine} {supply : Supply}
      -- It comes to this machine.
      (reached : setting.Reaches initial step certificate machine)
      -- The step has what it reads and what it needs.
      (reads : machine.Reads setting supply)
      (settled : machine.Settled certificate)
      (continues : machine.Continues initial certificate next supply)
      -- The rule gives the next machine.
      (rule : machine.next setting step supply = some after) :
      setting.Reaches initial (step + 1) next after

end Blanc.Nitro
