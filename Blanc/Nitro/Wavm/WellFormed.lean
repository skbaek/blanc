import Blanc.Nitro.Wavm.Step

/-!
# The machines that a program can come to

A commitment writes sizes in a fixed number of bytes, and a Merkle proof writes its height in one
byte. The type of a machine allows larger ones, and some others that no program comes to. The
machines here are those that a program from WebAssembly can come to, as far as the verifiers depend
on it. `Machine.WellFormed.next` proves that a step never leaves them.
-/

namespace Blanc.Nitro

/--
A memory is made of whole pages. It has at most as many as it may have, and that is no more than a
WebAssembly memory can have.
-/
def Memory.WellFormed (memory : Memory) : Prop :=
  pageSize ∣ memory.content.length ∧ memory.pages ≤ memory.maxPages.toNat ∧
    memory.maxPages.toNat ≤ 65536

/--
A function takes and returns no more values than 32 bits can count.
-/
def FunctionType.WellFormed (type : FunctionType) : Prop :=
  type.inputs.length < 2 ^ 32 ∧ type.outputs.length < 2 ^ 32

/--
A function has no more instructions, and no call of it has more local variables, than 32 bits can
count. The types by which it calls functions through a table are well formed.
-/
def Function.WellFormed (code : Function) : Prop :=
  code.length < 2 ^ 32 ∧ (∀ types, .init_frame types ∈ code → types.length < 2 ^ 32) ∧
    ∀ table type, .call_indirect table type ∈ code → type.WellFormed

/--
A table has no more entries than 32 bits can count, and their types are well formed.
-/
def Table.WellFormed (table : Table) : Prop :=
  table.elements.length < 2 ^ 32 ∧ ∀ element ∈ table.elements, element.type.WellFormed

/--
The parts of a module are no larger than the format of a WebAssembly program allows, which writes
the lengths of its lists in 32 bits.
-/
structure Module.WellFormed (module : Module) : Prop where
  /-- The memory. -/
  memory : module.memory.WellFormed
  /-- The number of global variables. -/
  globals : module.globals.length < 2 ^ 32
  /-- The number of tables, and each table. -/
  tables : module.tables.length < 2 ^ 32 ∧ ∀ table ∈ module.tables, table.WellFormed
  /-- The number of functions, and each function. -/
  functions : module.functions.length < 2 ^ 32 ∧ ∀ code ∈ module.functions, code.WellFormed

/--
A machine that a program can come to: its modules and the local variables of its calls are no larger
than a WebAssembly program can make them, and a cothread is running only if there is one.
-/
def Machine.WellFormed : Machine → Prop
  | .running state =>
    -- The modules, which 32 bits can number.
    (state.modules.length ≤ 2 ^ 32 ∧ ∀ module ∈ state.modules, module.WellFormed) ∧
    -- The local variables of every call that has not yet returned.
    (∀ thread ∈ state.main :: state.cothreads, ∀ frame ∈ thread.frames,
      frame.locals.length < 2 ^ 32) ∧
    -- The running cothread is the newest one.
    (state.recovery.isSome → state.cothreads ≠ [])
  -- A machine that has stopped has none of these.
  | .finished _ | .errored _ => True

end Blanc.Nitro
