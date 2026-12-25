import Blanc.Nitro.Wavm.Step

/-!
# The size limits of a machine

A commitment writes sizes in a fixed number of bytes, and a Merkle proof writes its height in one
byte. The limits here make everything fit. Every program that starts within them stays within them.
-/

namespace Blanc.Nitro

/--
A memory has at most as many pages as it may have, and no more than a WebAssembly memory can have.
-/
def Memory.WithinLimits (memory : Memory) : Prop :=
  memory.content.length ≤ memory.maxPages.toNat * pageSize ∧ memory.maxPages.toNat ≤ 65536

/--
A function has no more instructions, nor any call of it more local variables, than 32 bits can
count.
-/
def Function.WithinLimits (code : Function) : Prop :=
  code.length < 2 ^ 32 ∧ ∀ types, .init_frame types ∈ code → types.length < 2 ^ 32

/--
The parts of a module are no larger than the format of a WebAssembly program allows, which writes
the lengths of its lists in 32 bits.
-/
structure Module.WithinLimits (module : Module) : Prop where
  /-- The memory. -/
  memory : module.memory.WithinLimits
  /-- The number of global variables. -/
  globals : module.globals.length < 2 ^ 32
  /-- The number of tables, and of entries in each. -/
  tables : module.tables.length < 2 ^ 32 ∧ ∀ table ∈ module.tables, table.elements.length < 2 ^ 32
  /-- The number of functions, and each function. -/
  functions : module.functions.length < 2 ^ 32 ∧ ∀ code ∈ module.functions, code.WithinLimits

/--
Every module is within the limits and 32 bits can number them, and every call of a function has no
more local variables than its limit.
-/
def Machine.WithinLimits : Machine → Prop
  | .running state =>
    -- The modules.
    (state.modules.length ≤ 2 ^ 32 ∧ ∀ module ∈ state.modules, module.WithinLimits) ∧
    -- The local variables of every call that has not yet returned.
    ∀ thread ∈ state.main :: state.cothreads, ∀ frame ∈ thread.frames,
      frame.locals.length < 2 ^ 32
  -- A machine that has stopped has no modules and no calls.
  | .finished _ | .errored _ => True

end Blanc.Nitro
