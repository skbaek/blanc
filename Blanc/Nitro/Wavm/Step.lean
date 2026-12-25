import Blanc.Nitro.Wavm.Encoding
import Blanc.Nitro.Wavm.Arithmetic
import Jaune.Hash

/-!
# One step of a WAVM machine

`Machine.next` is the rule for one step in an Arbitrum dispute. It is written for the whole machine,
without regard to what a proof shows of it or to how a verifier works.

Sources:

* What an instruction does: `Machine::step_n` in `arbitrator/prover/src/machine.rs` of Nitro
  `v3.6.2`, compared with that of `v3.13.0`.
* What the steps of a dispute are: `OneStepProofEntry.sol` of `nitro-contracts` at `780366a0`. It
  says what becomes of a machine that has stopped, and it has the last step. Nitro's own validator
  also starts a dispute from a machine that has finished (`BoldMachine`, in
  `validator/server_arb/bold_machine.go` of Nitro `v3.6.2`).
* What the parent chain records of a message: `AbsBridge.sol` and `Messages.sol` of
  `nitro-contracts` at `780366a0`.

## Where no step is defined

`Machine.next` gives nothing where the program is not a valid one: a value has the wrong type, a
stack is empty, or a number names a function, variable or table that is not there. A program that
Nitro makes from valid WebAssembly does not reach these places. This is not the same as a program
that fails (`Halt.failure`), which is an ordinary step with a definite result.

The rule gives nothing in four other cases: if the supply is not what the instruction reads, after
the last step of a dispute, if the number of an instruction, a function or a module would need more
than 32 bits, and for a machine that is said to run a cothread and has none.

## Where the sources differ

* **A batch past the end of the inbox.** The Rust machine stops with a status of its own, "too
  far", that no contract knows. The rule here is that of the dispute on Ethereum: the read fails.
* **The last step.** Both sources let a program fail that has run for `2 ^ 43` steps. The Rust
  machine counts its own instructions, and a dispute has one step before the first of them, so it
  would stop one step later than the contract. The rule here is that of the contract.
* **Switching to a cothread, or removing one, where there is none.** The Rust machine has no check
  and would take the main thread for a cothread. The rule here is that this fails. Nitro uses
  these instructions only after it has started a cothread.
* **Setting a local variable that is not there.** The Rust machine fails, and the contracts accept
  no proof. No step is defined here, as for the other variables.
* **Reading a preimage from after its end.** The Rust machine reads no bytes, and this is the rule
  here. The contracts accept no proof of it for Keccak-256 and SHA-256.
-/

namespace Blanc.Nitro

open Jaune

/--
What stays the same through all the steps of a dispute.
-/
structure Setting where
  /-- The modules that the program starts with. -/
  program : List Module
  /-- How many of the sequencer's batches the program may read. -/
  maxInboxMessagesRead : U256
  /-- The Bridge's accumulator for each message of an inbox, by its number: a hash that covers the
  message and all those before it. -/
  accumulator : Inbox → Nat → Hash32
  /-- The blob with each versioned hash. -/
  blob : Hash32 → Bytes

/--
What a step needs from outside the machine. Most steps need nothing.
-/
inductive Supply where
  /-- Nothing. -/
  | nothing
  /-- The preimage of a hash. -/
  | preimage (content : Bytes)
  /-- The message with this number in an inbox. -/
  | message (inbox : Inbox) (index : BitVec 64) (content : Bytes)
  /-- The module to add. -/
  | module (linked : Module)

/--
The accumulator of an inbox after its first `count` messages. It is zero before the first message.
-/
def Setting.accumulatorAfter (setting : Setting) (inbox : Inbox) : (count : Nat) → Commitment
  -- There is no message yet.
  | 0 => zeroHash
  -- The last of `index + 1` messages is the one numbered `index`.
  | index + 1 => word (setting.accumulator inbox index)

/--
The number of bytes that come before the data in a message.
-/
def Inbox.headerSize : Inbox → Nat
  -- Five numbers of 8 bytes.
  | .sequencer => 40
  -- The kind of the message in 1 byte, the sender in 32, and 80 bytes of numbers.
  | .delayed => 113

/--
How many delayed messages a batch of the sequencer comes after: bytes 32 to 39 of the batch.
-/
def delayedCount (batch : Bytes) : Nat := Bytes.toNat (batch.extract 32 40)

/--
What the accumulator for message number `index` of an inbox must be if the message has these bytes.
-/
def Setting.messageAccumulator (setting : Setting) (index : Nat) (content : Bytes) :
    (inbox : Inbox) → Commitment
  -- The hash of the accumulator before it, of the batch, and of the accumulator of the delayed
  -- messages that this batch comes after.
  | .sequencer =>
    .keccak (setting.accumulatorAfter .sequencer index ++ .keccak (.raw content) ++
      setting.accumulatorAfter .delayed (delayedCount content))
  -- The hash of the accumulator before it and of the message. The message is hashed without the 12
  -- bytes in front of the sender's address, which are bytes 1 to 12, and its data by their hash.
  | .delayed =>
    .keccak (setting.accumulatorAfter .delayed index ++
      .keccak (.raw (content.extract 0 1) ++ .raw (content.extract 13 113) ++
        .keccak (.raw (content.drop 113))))

/--
The commitment by which a supply is recognised.
-/
def Supply.commitment (setting : Setting) : Supply → Commitment
  -- There is nothing to recognise.
  | .nothing => .raw []
  -- A preimage has its Keccak-256 hash. It has this one too if the step reads it by another hash.
  | .preimage content => .keccak (.raw content)
  -- A message has its accumulator.
  | .message inbox index content => setting.messageAccumulator index.toNat content inbox
  -- A module has its commitment.
  | .module linked => linked.commitment

/--
Whether `content` is what `hash` stands for.
-/
def PreimageKind.admits (setting : Setting) (hash content : Bytes) : PreimageKind → Bool
  -- It has this Keccak-256 or SHA-256 hash.
  | .keccak256 => (Bytes.keccak content).toBytes = hash
  | .sha256 => (Bytes.sha256 content).toBytes = hash
  -- It is the blob with this versioned hash. A blob has 4,096 words of 32 bytes.
  | .versionedHash => content = setting.blob hash.toU256 ∧ content.length = 4096 * 32

/--
The thread that is running. A machine that runs a cothread has one (`Machine.next`), and otherwise
the main thread stands in for it here.
-/
def Running.active (state : Running) : Thread :=
  match state.recovery with
  -- The main thread.
  | none => state.main
  -- The newest cothread.
  | some _ => state.cothreads.headD state.main

/--
Why an instruction does not simply go on to the next one.
-/
inductive Halt where
  /-- The instruction fails. -/
  | failure
  /-- The program ends. -/
  | finish

/--
What an instruction does to a running machine: it gives a result and a changed machine, or it
halts and leaves a changed machine, or, as `none`, the program is not valid. A machine that an
instruction leaves when it fails keeps what the instruction did to it before that.
-/
abbrev Execution := ExceptT Halt (StateT Running Option)

namespace Execution

/--
The instruction fails.
-/
def fail {α : Type} : Execution α := throw .failure

/--
The program is not valid, so no step is defined.
-/
def invalid {α : Type} : Execution α := liftM (none : Option α)

/--
The value in `x`. The instruction fails if there is none.
-/
def orFail {α : Type} : (x : Option α) → Execution α
  | some value => pure value
  | none => fail

/--
The value in `x`. The program is not valid if there is none.
-/
def orInvalid {α : Type} : (x : Option α) → Execution α
  | some value => pure value
  | none => invalid

/--
The thread that is running.
-/
def thread : Execution Thread := do return (← get).active

/--
Put `changed` in the place of the thread that is running.
-/
def setThread (changed : Thread) : Execution Unit := do
  let state ← get
  match state.recovery with
  -- The main thread.
  | none => set { state with main := changed }
  -- The newest cothread.
  | some _ => set { state with cothreads := changed :: state.cothreads.tail }

/--
Push a value.
-/
def push (value : Value) : Execution Unit := do
  let running ← thread
  setThread { running with values := value :: running.values }

/--
Pop a value.
-/
def pop : Execution Value := do
  let running ← thread
  match running.values with
  | [] => invalid
  | top :: below =>
    setThread { running with values := below }
    return top

/--
Push an integer.
-/
def pushInteger : (width : Width) → (x : BitVec width.bits) → Execution Unit
  | .w32, x => push (.i32 x)
  | .w64, x => push (.i64 x)

/--
Pop an integer. The program is not valid if the value is not an integer of this width.
-/
def popInteger : (width : Width) → Execution (BitVec width.bits)
  | .w32 => do
    let .i32 x ← pop | invalid
    return x
  | .w64 => do
    let .i64 x ← pop | invalid
    return x

/--
The innermost frame.
-/
def frame : Execution Frame := do
  orInvalid (← thread).frames.head?

/--
The module that is running.
-/
def module : Execution Module := do
  let state ← get
  orInvalid state.modules[state.pc.module.toNat]?

/--
Put `changed` in the place of the module that is running.
-/
def setModule (changed : Module) : Execution Unit := do
  let state ← get
  set { state with modules := state.modules.set state.pc.module.toNat changed }

/--
Go on at another place in the program.
-/
def goTo (pc : ProgramCounter) : Execution Unit := do
  let state ← get
  set { state with pc }

/--
The sum of two numbers, if it is below `2 ^ 32`.
-/
def addIndex (a b : Index) : Execution Index :=
  if a.toNat + b.toNat < 2 ^ 32 then return a + b else invalid

/--
Push what a called function needs to know: where to return to, the module that called, and the
number of the first internal function of that module.
-/
def pushCall (caller internals : Index) : Execution Unit := do
  push (.internalRef (← get).pc)
  push (.i32 caller)
  push (.i32 internals)

/--
Call a function on behalf of the caller of the running function.
-/
def callForCaller (module function : Index) : Execution Unit := do
  let current ← frame
  pushCall current.callerModule current.callerModuleInternals
  goTo ⟨module, function, 0⟩

/--
Write `piece` to memory from `address` on and push how many bytes it has.
-/
def deliver (address : Nat) (piece : Bytes) : Execution Unit := do
  let current ← module
  setModule { current with memory := ← orFail (current.memory.write address piece) }
  push (.i32 (.ofNat 32 piece.length))

end Execution

open Execution

/--
What an instruction does, once the machine is set to go on with the instruction after it.
-/
def Instruction.execute (setting : Setting) (supply : Supply) : Instruction → Execution Unit
  -- Fail.
  | .unreachable => fail
  -- Do nothing.
  | .nop => return
  -- Take off the innermost frame and go where it says.
  | .return => do
    let current ← thread
    match current.frames with
    | [] => invalid
    | innermost :: outer =>
      setThread { current with frames := outer }
      match innermost.returnTo with
      | .internalRef pc => goTo pc
      -- There is nowhere to return to.
      | .refNull => fail
      -- This is not a place to return to.
      | _ => invalid
  -- The function called is given the same caller as this one.
  | .call function => do callForCaller (← get).pc.module function
  -- So is one that is called through a table.
  | .call_indirect number type => do
    let index ← popInteger .w32
    let table ← orInvalid (← module).tables[number.toNat]?
    -- It fails if the table has no such entry, or one of another type, or an empty one.
    let element ← orFail table.elements[index.toNat]?
    if element.type ≠ type then fail
    match element.value with
    | .funcRef function => callForCaller (← get).pc.module function
    | .refNull => fail
    | _ => invalid
  -- Push the variable.
  | .local_get index => do push (← orInvalid (← frame).locals[index.toNat]?)
  -- Put the popped value in the place of the variable, in the innermost frame.
  | .local_set index => do
    let value ← pop
    let current ← thread
    match current.frames with
    | [] => invalid
    | innermost :: outer =>
      if innermost.locals.length ≤ index.toNat then invalid
      let changed := { innermost with locals := innermost.locals.set index.toNat value }
      setThread { current with frames := changed :: outer }
  -- Push the variable.
  | .global_get index => do push (← orInvalid (← module).globals[index.toNat]?)
  -- Put the popped value in the place of the variable.
  | .global_set index => do
    let value ← pop
    let current ← module
    if current.globals.length ≤ index.toNat then invalid
    setModule { current with globals := current.globals.set index.toNat value }
  -- Push the bytes at the address, as a value. It fails if they go past the end of the memory.
  | .load operation offset => do
    let base ← popInteger .w32
    let bytes ← orFail ((← module).memory.read (offset.toNat + base.toNat) operation.size)
    push (operation.value (littleEndianValue bytes))
  -- Write the bytes of the popped value. It fails if they go past the end of the memory.
  | .store operation offset => do
    let bytes ← orInvalid (operation.bytes (← pop))
    let base ← popInteger .w32
    let current ← module
    let memory ← orFail (current.memory.write (offset.toNat + base.toNat) bytes)
    setModule { current with memory }
  -- Push the size in pages.
  | .memory_size => do push (.i32 (.ofNat 32 (← module).memory.pages))
  -- Push the old size, or the number with every bit set if the memory cannot grow so far.
  | .memory_grow => do
    let added ← popInteger .w32
    let current ← module
    let memory := current.memory
    if memory.pages + added.toNat ≤ memory.maxPages.toNat then
      let content := memory.content ++ List.replicate (added.toNat * pageSize) 0
      setModule { current with memory := { memory with content } }
      push (.i32 (.ofNat 32 memory.pages))
    else push (.i32 (-1))
  -- Pop a value and forget it.
  | .drop => do let _ ← pop
  -- Keep the lower value unless the popped number is zero.
  | .select => do
    let condition ← popInteger .w32
    let upper ← pop
    let lower ← pop
    push (if condition = 0 then upper else lower)
  -- Push the number that the instruction holds.
  | .i32_const x => push (.i32 x)
  | .i64_const x => push (.i64 x)
  | .f32_const bits => push (.f32 bits)
  | .f64_const bits => push (.f64 bits)
  -- What holds is pushed as one, and what does not as zero.
  | .eqz width => do push (.i32 (if (← popInteger width) = 0 then 1 else 0))
  -- The lower number comes first in the comparison.
  | .compare width operation => do
    let b ← popInteger width
    let a ← popInteger width
    push (.i32 (if operation.holds a b then 1 else 0))
  -- Push the count.
  | .count width operation => do pushInteger width (operation.apply (← popInteger width))
  -- The lower number comes first in the operation. It fails where the operation has no result.
  | .compute width operation => do
    let b ← popInteger width
    let a ← popInteger width
    pushInteger width (← orFail (operation.apply a b))
  -- Push the converted value.
  | .convert operation => do push (← orInvalid (operation.apply (← pop)))
  -- Take what the call pushed, and enter the function.
  | .init_frame types => do
    let callerModuleInternals ← popInteger .w32
    let callerModule ← popInteger .w32
    let returnTo ← pop
    let locals := types.map ValueType.initial
    let current ← thread
    let entered := { returnTo, locals, callerModule, callerModuleInternals }
    setThread { current with frames := entered :: current.frames }
  -- Go to the instruction with this number.
  | .jump target => do goTo { (← get).pc with instruction := target }
  -- Do so unless the popped number is zero.
  | .jump_if target => do
    let condition ← popInteger .w32
    if condition ≠ 0 then goTo { (← get).pc with instruction := target }
  -- Move the top value to the internal stack.
  | .move_to_internal => do
    let value ← pop
    let state ← get
    set { state with internalStack := value :: state.internalStack }
  -- Move the top value of the internal stack back.
  | .move_from_internal => do
    let state ← get
    match state.internalStack with
    | [] => invalid
    | top :: below =>
      set { state with internalStack := below }
      push top
  -- Push the top value once more.
  | .dup => do
    let value ← pop
    push value
    push value
  -- The running module is the caller of the function called.
  | .cross_module_call number function => do
    pushCall (← get).pc.module (← module).internalsOffset
    goTo ⟨number, function, 0⟩
  -- The function called is given the same caller as this one.
  | .cross_module_forward number function => callForCaller number function
  -- The internal functions of a module have the numbers from its `internalsOffset` on.
  | .cross_module_internal_call number => do
    let called ← popInteger .w32
    let target ← orInvalid (← get).modules[called.toNat]?
    pushCall (← get).pc.module (← module).internalsOffset
    goTo ⟨called, ← addIndex target.internalsOffset number, 0⟩
  -- The caller's module is that of the innermost frame.
  | .caller_module_internal_call number => do
    pushCall (← get).pc.module (← module).internalsOffset
    let current ← frame
    -- It fails if the caller's module has no internal functions.
    if current.callerModuleInternals = 0 then fail
    goTo ⟨current.callerModule, ← addIndex current.callerModuleInternals number, 0⟩
  -- Write the hash with the popped number to memory. It fails if there is none with this number,
  -- or if the 32 bytes at the address are not a whole word of the memory.
  | .get_global_state_bytes32 => do
    let address ← popInteger .w32
    let index ← popInteger .w32
    let globalState := (← get).globalState
    let value ← match index.toNat with
      | 0 => pure globalState.blockHash
      | 1 => pure globalState.sendRoot
      | _ => fail
    let current ← module
    let _ ← orFail (current.memory.readWord address.toNat)
    let memory ← orFail (current.memory.write address.toNat value.toBytes)
    setModule { current with memory }
  -- Read a hash from memory in the same way, and put it in the global state.
  | .set_global_state_bytes32 => do
    let address ← popInteger .w32
    let index ← popInteger .w32
    let value := Bytes.toU256 (← orFail ((← module).memory.readWord address.toNat))
    let state ← get
    match index.toNat with
    | 0 => set { state with globalState := { state.globalState with blockHash := value } }
    | 1 => set { state with globalState := { state.globalState with sendRoot := value } }
    | _ => fail
  -- Push the position with the popped number. It fails if there is none with this number.
  | .get_global_state_u64 => do
    let index ← popInteger .w32
    let globalState := (← get).globalState
    match index.toNat with
    | 0 => push (.i64 globalState.inboxPosition)
    | 1 => push (.i64 globalState.positionInMessage)
    | _ => fail
  -- Put the popped value in the place of the position with this number.
  | .set_global_state_u64 => do
    let value ← popInteger .w64
    let index ← popInteger .w32
    let state ← get
    match index.toNat with
    | 0 => set { state with globalState := { state.globalState with inboxPosition := value } }
    | 1 => set { state with globalState := { state.globalState with positionInMessage := value } }
    | _ => fail
  -- Replace the hash in memory by the 32 bytes of its preimage from `offset` on, or by as many as
  -- there are. The rest of the hash stays.
  | .read_preimage kind => do
    let offset ← popInteger .w32
    let address ← popInteger .w32
    if offset.toNat % 32 ≠ 0 then fail
    let hash ← orFail ((← module).memory.readWord address.toNat)
    match supply with
    | .preimage content =>
      if kind.admits setting hash content = false then invalid
      deliver address.toNat (content.extract offset.toNat (offset.toNat + 32))
    | _ => invalid
  -- Write the 32 bytes of the message from `offset` on, or as many as there are.
  | .read_inbox_message inbox => do
    let offset ← popInteger .w32
    let address ← popInteger .w32
    let index ← popInteger .w64
    -- It fails for a batch that the program may not read.
    if inbox = .sequencer ∧ setting.maxInboxMessagesRead.toNat ≤ index.toNat then fail
    let _ ← orFail ((← module).memory.readWord address.toNat)
    match supply with
    | .message suppliedInbox suppliedIndex content =>
      if suppliedInbox ≠ inbox ∨ suppliedIndex ≠ index then invalid
      if content.length < inbox.headerSize then invalid
      -- The Bridge must have accepted this message.
      let accumulator := setting.accumulator inbox index.toNat
      if (supply.commitment setting).bytes ≠ accumulator.toBytes then invalid
      deliver address.toNat (content.extract offset.toNat (offset.toNat + 32))
    | _ => invalid
  -- End the program.
  | .halt_and_set_finished => throw .finish
  -- Add the module whose commitment is in memory, and push its number.
  | .link_module => do
    let address ← popInteger .w32
    let hash ← orFail ((← module).memory.readWord address.toNat)
    match supply with
    | .module linked =>
      if (supply.commitment setting).bytes ≠ hash then invalid
      let state ← get
      let count := state.modules.length
      if 2 ^ 32 ≤ count then invalid
      set { state with modules := state.modules ++ [linked] }
      push (.i32 (.ofNat 32 count))
    | _ => invalid
  -- Remove the last module.
  | .unlink_module => do
    let state ← get
    set { state with modules := state.modules.dropLast }
  -- Add a cothread with empty stacks. It fails inside a cothread.
  | .new_cothread => do
    let state ← get
    if state.recovery.isSome then fail
    set { state with cothreads := ⟨[], []⟩ :: state.cothreads }
  -- Remove the newest cothread. It fails inside a cothread, and if there is none.
  | .pop_cothread => do
    let state ← get
    if state.recovery.isSome ∨ state.cothreads = [] then fail
    set { state with cothreads := state.cothreads.tail }
  -- Go to the main thread if the offset is zero, and otherwise to the newest cothread. It fails if
  -- there is no cothread, or if the thread to go to is running already.
  | .switch_thread offset => do
    let state ← get
    if state.cothreads = [] ∨ (state.recovery.isSome ↔ offset ≠ 0) then fail
    if offset = 0 then set { state with recovery := none }
    -- If the cothread fails, the main thread goes on `offset` instructions after this one.
    else
      let after ← addIndex state.pc.instruction offset
      set { state with recovery := some { state.pc with instruction := after - 1 } }

/--
The instruction that a running machine comes to next.
-/
def Running.instruction (state : Running) : Option Instruction := do
  let module ← state.modules[state.pc.module.toNat]?
  let function ← module.functions[state.pc.function.toNat]?
  function[state.pc.instruction.toNat]?

/--
What becomes of a running machine whose instruction has failed, where `state` is the machine that
the instruction leaves.
-/
def Running.afterFailure (state : Running) : Machine :=
  match state.recovery with
  -- In the main thread the program fails.
  | none => .errored state.globalState
  -- In a cothread the main thread goes on instead. The cothread keeps its stacks.
  | some pc => .running { state with pc, recovery := none }

/--
The machine after a running machine has carried out one instruction.
-/
def Running.next (setting : Setting) (supply : Supply) (state : Running) : Option Machine := do
  -- No step is defined if there is no next instruction.
  let instruction ← state.instruction
  -- By default the machine goes on with the instruction after this one.
  let following : Execution Unit := do
    let pc := state.pc
    goTo { pc with instruction := ← addIndex pc.instruction 1 }
  match ← (following *> instruction.execute setting supply).run state with
  | (.ok _, after) => some (.running after)
  | (.error .finish, after) => some (.finished after.globalState)
  | (.error .failure, after) => some after.afterFailure

/--
The machine that starts a program. It is about to enter the first function of the first module,
which has no caller and nowhere to return to.
-/
def Setting.start (setting : Setting) (globalState : GlobalState) : Machine :=
  .running
    { globalState
      modules := setting.program
      pc := ⟨0, 0, 0⟩
      internalStack := []
      main := ⟨[.i32 0, .i32 0, .refNull], []⟩
      cothreads := []
      recovery := none }

/--
The number of the last step that a dispute may have. The first is number zero.
-/
def lastStep : Nat := 2 ^ 43 - 1

/--
The machine after step number `step` of a dispute, or nothing where no step is defined.
-/
def Machine.next (setting : Setting) (step : Nat) (supply : Supply) (machine : Machine) :
    Option Machine :=
  -- A dispute has no step after the last one.
  if lastStep < step then none
  else match machine with
    -- A program that has ended is started again at step zero if there is a batch left to read.
    -- Otherwise the machine stays as it is.
    | .finished globalState =>
      if step = 0 ∧ globalState.inboxPosition.toNat < setting.maxInboxMessagesRead.toNat then
        some (setting.start globalState)
      else some (.finished globalState)
    -- A program that has failed stays so.
    | .errored globalState => some (.errored globalState)
    -- A running program carries out an instruction.
    | .running state => do
      -- No step is defined if a cothread is said to run and there is none.
      guard (state.recovery.isSome → state.cothreads ≠ [])
      -- At the last step the program fails instead, also inside a cothread, since it has run for
      -- too long.
      if step = lastStep then some (.errored state.globalState) else state.next setting supply

end Blanc.Nitro
