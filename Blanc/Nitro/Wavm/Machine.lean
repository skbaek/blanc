import Mathlib.Data.BitVec
import Jaune.Basic

/-!
# The state of a WAVM machine

WAVM is the WebAssembly variant in which Arbitrum Nitro settles disputes. This file defines the
whole state of its machine, as the Rust prover of Nitro keeps it, with no reference to either
on-chain verifier or to what a proof shows of the state.

Sources, in `arbitrator/prover/src` of Nitro `v3.6.2`: `value.rs`, `wavm.rs`, `memory.rs`,
`machine.rs`. WAVM has floating-point values and moves them about, but it never computes with
them: Nitro replaces every floating-point operation by a call of integer code.
-/

namespace Blanc.Nitro

open Jaune

/--
The number of a module, of a function in its module, or of an instruction in its function.
-/
abbrev Index := BitVec 32

/--
The place of an instruction in the program.
-/
structure ProgramCounter where
  /-- The number of the module. -/
  module : Index
  /-- The number of the function in that module. -/
  function : Index
  /-- The number of the instruction in that function. -/
  instruction : Index
  deriving DecidableEq

/--
The types of the values.
-/
inductive ValueType where
  /-- A 32-bit integer. -/
  | i32
  /-- A 64-bit integer. -/
  | i64
  /-- A 32-bit floating-point number. -/
  | f32
  /-- A 64-bit floating-point number. -/
  | f64
  /-- The reference to nothing. -/
  | refNull
  /-- A reference to a function. -/
  | funcRef
  /-- A place in the program to return to. -/
  | internalRef
  deriving DecidableEq

/--
A value on a stack, in a local or global variable, or in a table.
-/
inductive Value where
  /-- A 32-bit integer. -/
  | i32 (x : BitVec 32)
  /-- A 64-bit integer. -/
  | i64 (x : BitVec 64)
  /-- A 32-bit floating-point number, given by its bits. -/
  | f32 (bits : BitVec 32)
  /-- A 64-bit floating-point number, given by its bits. -/
  | f64 (bits : BitVec 64)
  /-- The reference to nothing. -/
  | refNull
  /-- A reference to the function with this number in the module that holds the value. -/
  | funcRef (function : Index)
  /-- A place in the program to return to. -/
  | internalRef (pc : ProgramCounter)
  deriving DecidableEq

/--
The type of a function: the types of what it takes and of what it returns.
-/
structure FunctionType where
  /-- The types of the arguments, the first argument first. -/
  inputs : List ValueType
  /-- The types of the results, the first result first. -/
  outputs : List ValueType
  deriving DecidableEq

/--
The two widths of integers.
-/
inductive Width where
  /-- 32 bits. -/
  | w32
  /-- 64 bits. -/
  | w64
  deriving DecidableEq

/--
The number of bits of a width.
-/
abbrev Width.bits : Width → Nat
  -- The narrow integers.
  | .w32 => 32
  -- The wide integers.
  | .w64 => 64

/--
The comparisons of two integers, with WebAssembly's names. `_s` reads both as signed numbers and
`_u` as unsigned ones.
-/
inductive Comparison where
  | eq | ne | lt_s | lt_u | gt_s | gt_u | le_s | le_u | ge_s | ge_u
  deriving DecidableEq

/--
The operations on one integer, with WebAssembly's names: the number of zero bits at the top
(`clz`) and at the bottom (`ctz`), and the number of one bits (`popcnt`).
-/
inductive BitCount where
  | clz | ctz | popcnt
  deriving DecidableEq

/--
The operations on two integers, with WebAssembly's names. `_s` reads both as signed numbers and
`_u` as unsigned ones.
-/
inductive Arithmetic where
  | add | sub | mul | div_s | div_u | rem_s | rem_u
  | and | or | xor | shl | shr_s | shr_u | rotl | rotr
  deriving DecidableEq

/--
The conversions of one value into another, with WebAssembly's names. The type in front is that of
the result.
-/
inductive Conversion where
  | i32_wrap_i64 | i64_extend_i32_s | i64_extend_i32_u
  | i32_reinterpret_f32 | i64_reinterpret_f64 | f32_reinterpret_i32 | f64_reinterpret_i64
  | i32_extend8_s | i32_extend16_s | i64_extend8_s | i64_extend16_s | i64_extend32_s
  deriving DecidableEq

/--
The reads of memory, with WebAssembly's names. The type in front is that of the result. A number
after `load` is how many bits are read when they are fewer than the result has.
-/
inductive Load where
  | i32_load | i64_load | f32_load | f64_load
  | i32_load8_s | i32_load8_u | i32_load16_s | i32_load16_u
  | i64_load8_s | i64_load8_u | i64_load16_s | i64_load16_u | i64_load32_s | i64_load32_u
  deriving DecidableEq

/--
The writes of memory, with WebAssembly's names. The type in front is that of the value. A number
after `store` is how many of its low bits are written when they are not all.
-/
inductive Store where
  | i32_store | i64_store | f32_store | f64_store
  | i32_store8 | i32_store16 | i64_store8 | i64_store16 | i64_store32
  deriving DecidableEq

/--
The hash functions whose preimages a program can ask for.
-/
inductive PreimageKind where
  /-- Keccak-256. -/
  | keccak256
  /-- SHA-256. -/
  | sha256
  /-- The versioned hash of an EIP-4844 blob. -/
  | versionedHash
  deriving DecidableEq

/--
The two queues of messages from the parent chain.
-/
inductive Inbox where
  /-- The batches that the sequencer posts. -/
  | sequencer
  /-- The messages that reach the chain without the sequencer. -/
  | delayed
  deriving DecidableEq

/--
The instructions of WAVM. Those that WebAssembly has keep its names.
-/
inductive Instruction where
  /-- Fail. -/
  | unreachable
  /-- Do nothing. -/
  | nop
  /-- Leave the function. -/
  | return
  /-- Call a function of the same module. -/
  | call (function : Index)
  /-- Call the function in a table of the module, if it has the type `type`. -/
  | call_indirect (table : Index) (type : FunctionType)
  /-- Push a local variable. -/
  | local_get (index : Index)
  /-- Pop a value into a local variable. -/
  | local_set (index : Index)
  /-- Push a global variable. -/
  | global_get (index : Index)
  /-- Pop a value into a global variable. -/
  | global_set (index : Index)
  /-- Push a value read from memory, `offset` bytes after the popped address. -/
  | load (operation : Load) (offset : BitVec 64)
  /-- Pop a value and write it to memory, `offset` bytes after the popped address. -/
  | store (operation : Store) (offset : BitVec 64)
  /-- Push the size of the memory in pages. -/
  | memory_size
  /-- Add pages to the memory. -/
  | memory_grow
  /-- Pop a value. -/
  | drop
  /-- Keep one of two values. -/
  | select
  /-- Push a 32-bit integer. -/
  | i32_const (x : BitVec 32)
  /-- Push a 64-bit integer. -/
  | i64_const (x : BitVec 64)
  /-- Push a 32-bit floating-point number. -/
  | f32_const (bits : BitVec 32)
  /-- Push a 64-bit floating-point number. -/
  | f64_const (bits : BitVec 64)
  /-- Replace an integer by whether it is zero. -/
  | eqz (width : Width)
  /-- Replace two integers by the result of a comparison. -/
  | compare (width : Width) (operation : Comparison)
  /-- Replace an integer by a count of its bits. -/
  | count (width : Width) (operation : BitCount)
  /-- Replace two integers by the result of an operation. -/
  | compute (width : Width) (operation : Arithmetic)
  /-- Replace a value by its conversion. -/
  | convert (operation : Conversion)
  /-- Enter a function whose local variables have these types, the arguments first. -/
  | init_frame (locals : List ValueType)
  /-- Go to another instruction of the function. -/
  | jump (target : Index)
  /-- Go to another instruction of the function if the popped number is not zero. -/
  | jump_if (target : Index)
  /-- Move a value from the value stack to the internal stack. -/
  | move_to_internal
  /-- Move a value from the internal stack to the value stack. -/
  | move_from_internal
  /-- Push the top value once more. -/
  | dup
  /-- Call a function of another module. -/
  | cross_module_call (module function : Index)
  /-- Call a function of another module on behalf of the caller. -/
  | cross_module_forward (module function : Index)
  /-- Call an internal function, the one with this number, of the popped module. -/
  | cross_module_internal_call (number : Index)
  /-- Call an internal function, the one with this number, of the caller's module. -/
  | caller_module_internal_call (number : Index)
  /-- Write a 32-byte word of the global state to memory. -/
  | get_global_state_bytes32
  /-- Set a 32-byte word of the global state from memory. -/
  | set_global_state_bytes32
  /-- Push a number of the global state. -/
  | get_global_state_u64
  /-- Pop a value into a number of the global state. -/
  | set_global_state_u64
  /-- Read up to 32 bytes of the preimage of a hash in memory. -/
  | read_preimage (kind : PreimageKind)
  /-- Read up to 32 bytes of a message from the parent chain. -/
  | read_inbox_message (inbox : Inbox)
  /-- End the program. -/
  | halt_and_set_finished
  /-- Add the module whose hash is in memory. -/
  | link_module
  /-- Remove the last module. -/
  | unlink_module
  /-- Start a cothread. -/
  | new_cothread
  /-- Remove the newest cothread. -/
  | pop_cothread
  /-- Go to the main thread if `offset` is zero, and to the newest cothread otherwise. If the
  cothread fails, the main thread goes on `offset` instructions after this one. -/
  | switch_thread (offset : Index)
  deriving DecidableEq

/--
A function: its instructions.
-/
abbrev Function := List Instruction

/--
The memory of a module.
-/
structure Memory where
  /-- The content, a byte for each address from zero on. -/
  content : Bytes
  /-- The largest number of pages, of 65,536 bytes each, that the memory may have. -/
  maxPages : BitVec 64

/--
An entry of a table: a function, or nothing.
-/
structure TableElement where
  /-- The type of the function. -/
  type : FunctionType
  /-- The reference to the function, or the reference to nothing. -/
  value : Value

/--
A table of functions, through which a program calls a function that it chooses as it runs.
-/
structure Table where
  /-- The type of the entries. -/
  type : ValueType
  /-- The entries. -/
  elements : List TableElement

/--
A module: a part of the program with its own functions, variables, tables and memory.
-/
structure Module where
  /-- The global variables. -/
  globals : List Value
  /-- The memory. -/
  memory : Memory
  /-- The tables. -/
  tables : List Table
  /-- The functions. -/
  functions : List Function
  /-- A word that keeps two modules with the same content apart. -/
  extraHash : Hash32
  /-- The number of the first internal function. Nitro adds these to the end of a module. -/
  internalsOffset : Index

/--
What a function that was entered and not yet left keeps.
-/
structure Frame where
  /-- Where to go on when the function is left, or the reference to nothing. -/
  returnTo : Value
  /-- The local variables, the arguments first. -/
  locals : List Value
  /-- The number of the module that called. -/
  callerModule : Index
  /-- The number of the first internal function of that module, or zero if it has none. -/
  callerModuleInternals : Index

/--
The two stacks that a thread works on.
-/
structure Thread where
  /-- The values, the top first. -/
  values : List Value
  /-- The frames of the functions entered and not yet left, the innermost first. -/
  frames : List Frame

/--
What a program takes from its last run and leaves for its next.
-/
structure GlobalState where
  /-- The hash of the last block that the program made. -/
  blockHash : Hash32
  /-- The root of the messages to the parent chain. -/
  sendRoot : Hash32
  /-- How many of the sequencer's batches have been used up. -/
  inboxPosition : BitVec 64
  /-- How many messages of the next batch have been used up. -/
  positionInMessage : BitVec 64

/--
A machine that is running.
-/
structure Running where
  /-- The global state. -/
  globalState : GlobalState
  /-- The modules of the program. -/
  modules : List Module
  /-- The place of the next instruction. -/
  pc : ProgramCounter
  /-- The internal stack, which all threads share, the top first. -/
  internalStack : List Value
  /-- The main thread. -/
  main : Thread
  /-- The cothreads, the newest first. Only the newest can run. -/
  cothreads : List Thread
  /-- Nothing while the main thread runs. While a cothread runs, this is where the main thread
  goes on if the cothread fails. -/
  recovery : Option ProgramCounter

/--
A machine. One that has stopped is only its global state, since nothing else of it matters again.
-/
inductive Machine where
  /-- The machine is running. -/
  | running (state : Running)
  /-- The program came to its end. -/
  | finished (globalState : GlobalState)
  /-- The program failed. -/
  | errored (globalState : GlobalState)

end Blanc.Nitro
