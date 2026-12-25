import Blanc.Nitro.Wavm.Step

/-!
# Sizes in a machine

The type of a machine puts no bound on the lengths of its lists, and a commitment writes them in a
fixed number of bytes. Two bounds are stated here. `Machine.WellFormed` is what a commitment needs
if it is to settle what the machine is, and both directions of the headlines use it.
`Machine.IndicesFit` keeps the proofs of an honest party short, and only the direction about that
party uses it.

A machine keeps the first from its start on (`Machine.wellFormed_next`), and also both together
(`Machine.fits_next`).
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
A table has no more entries than 32 bits can count, and their types are well formed.
-/
def Table.WellFormed (table : Table) : Prop :=
  table.elements.length < 2 ^ 32 ∧ ∀ element ∈ table.elements, element.type.WellFormed

/--
A module within the limits that the format of a WebAssembly program sets for its memory, its tables
and the types of its functions.
-/
structure Module.WellFormed (module : Module) : Prop where
  /-- The memory. -/
  memory : module.memory.WellFormed
  /-- The tables. -/
  tables : ∀ table ∈ module.tables, table.WellFormed
  /-- The types by which its functions call others through a table. -/
  types : ∀ code ∈ module.functions, ∀ table type, .call_indirect table type ∈ code →
    type.WellFormed

/--
Every module of a machine is well formed.
-/
def Machine.WellFormed : Machine → Prop
  | .running state => ∀ module ∈ state.modules, module.WellFormed
  -- A machine that has stopped has no modules.
  | .finished _ | .errored _ => True

/--
Every global variable, table, function and instruction of a module has a number of 32 bits, and so
has every local variable of its functions.
-/
structure Module.IndicesFit (module : Module) : Prop where
  /-- The global variables. -/
  globalCount : module.globals.length < 2 ^ 32
  /-- The tables. -/
  tableCount : module.tables.length < 2 ^ 32
  /-- The functions. -/
  functionCount : module.functions.length < 2 ^ 32
  /-- The instructions. -/
  instructionCount : ∀ code ∈ module.functions, code.length < 2 ^ 32
  /-- The local variables, which are made as a function is entered. -/
  localCount : ∀ code ∈ module.functions, ∀ types, .init_frame types ∈ code → types.length < 2 ^ 32

/--
Everything in a machine that instructions name by a number has one of 32 bits, as it has in every
program that Nitro makes.
-/
def Machine.IndicesFit : Machine → Prop
  | .running state =>
    -- The modules, and what is in them.
    (state.modules.length ≤ 2 ^ 32 ∧ ∀ module ∈ state.modules, module.IndicesFit) ∧
      -- The local variables of every call that has not yet returned.
      ∀ thread ∈ state.main :: state.cothreads, ∀ frame ∈ thread.frames,
        frame.locals.length < 2 ^ 32
  -- A machine that has stopped has none of these.
  | .finished _ | .errored _ => True

end Blanc.Nitro
