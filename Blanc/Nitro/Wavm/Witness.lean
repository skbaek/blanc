import Blanc.Nitro.Wavm.Step

/-!
# The proof bytes of an honest party

`Machine.witness` builds, from the machine before a step, the bytes that prove the step to an
on-chain verifier. Both verifiers accept these bytes.

Sources: `Machine::serialize_proof` in `arbitrator/prover/src/machine.rs` of Nitro `v3.6.2`, and
`Deserialize.sol` of `nitro-contracts` at `780366a0`. The bytes here are fewer than those that Nitro
sends, since they leave out what the verifiers do not read.

They are written as a `Commitment`, that is as a string with hashes in it that says how each hash
was made.
-/

namespace Blanc.Nitro

open Jaune

/--
The hash next to the path from a leaf to the root of a Merkle tree, `layer` layers above the
leaves. The path itself is at `leafIndex / 2 ^ layer` there, and its neighbour differs from it in
the last bit.
-/
def merkleSibling (tag : String) (leaf : Nat → Commitment) (leafIndex layer : Nat) : Commitment :=
  merkleNode tag leaf layer ((leafIndex / 2 ^ layer) ^^^ 1)

/--
The proof that a leaf is in a Merkle tree of this height: the height in one byte, and the hashes
next to the path to the root, the lowest first.
-/
def merkleProof (tag : String) (leaf : Nat → Commitment) (height leafIndex : Nat) : Commitment :=
  number 1 height ++ join ((List.range height).map (merkleSibling tag leaf leafIndex))

/--
The proof that a leaf is in the Merkle tree over a list.
-/
def listProof (tag : String) (leaves : List Commitment) (leafIndex : Nat) : Commitment :=
  merkleProof tag (leafAt leaves) (Nat.clog 2 leaves.length) leafIndex

/--
A stack of values with its top `count` values shown: the hash of what lies below them, how many
are shown, and these values, the lowest first.
-/
def shownValues (count : Nat) (values : List Value) : Commitment :=
  -- A stack may have fewer values than that.
  let shown := values.take count
  valuesHash (values.drop count) ++ number 32 shown.length ++
    join (shown.reverse.map Value.encoding)

/--
A thread's stack of frames with its innermost frame shown.
-/
def Thread.shownFrames (thread : Thread) : Commitment :=
  match thread.frames with
  -- There is no frame to show.
  | [] => zeroHash ++ number 1 0
  -- The hash of the outer frames, the number one, and the innermost frame.
  | innermost :: outer =>
    Thread.framesHash { thread with frames := outer } ++ number 1 1 ++
      innermost.encoding innermost.returnTo.encoding

/--
The hashes that stand for a stack of the threads that are not running, where `hash` gives the hash
of this stack for a thread: first the main thread or, if that is running, the newest cothread, and
then the other cothreads.
-/
def Running.waiting (state : Running) (hash : Thread → Commitment) : Commitment :=
  (match state.recovery with
    -- The main thread is running.
    | none => (state.cothreads.map hash).headD absentHash
    -- The newest cothread is running.
    | some _ => hash state.main) ++
  stackHash "cothread:" (state.cothreads.tail.map hash)

/--
The thread that is running. Without a cothread it is the main thread.
-/
def Running.active (state : Running) : Thread :=
  match state.recovery with
  | none => state.main
  | some _ => state.cothreads.headD state.main

/--
A running machine as the verifiers read it: everything that its commitment covers, with the top of
each stack of the running thread shown.
-/
def Running.shown (state : Running) : Commitment :=
  -- The status of a running machine.
  number 1 0 ++
  -- No instruction pops more than three values.
  shownValues 3 state.active.values ++ state.waiting Thread.valuesHash ++
  -- Only one instruction pops a value of the internal stack.
  shownValues 1 state.internalStack ++
  -- The frames.
  state.active.shownFrames ++ state.waiting Thread.framesHash ++
  -- The other parts.
  state.rest

/--
A module with the proof that it is number `index` of these.
-/
def shownModule (modules : List Module) (index : Nat) (module : Module) : Commitment :=
  module.encoding module.memory.encoding ++
    listProof "Module merkle tree:" (modules.map Module.commitment) index

/--
The next instruction, shown with those that share its leaf, and the proofs that this
leaf is in the function and the function in the module.
-/
def shownInstruction (pc : ProgramCounter) (module : Module) : Commitment :=
  -- The function.
  let code := (module.functions[pc.function.toNat]?).getD []
  -- The number of the leaf.
  let position := pc.instruction.toNat / chunkSize
  code.chunk position ++
    listProof "Instruction merkle tree:" code.chunks position ++
    listProof "Function merkle tree:" (module.functions.map Function.commitment)
      pc.function.toNat

/--
The leaf number `position` of a memory, with the proof that it is in the memory.
-/
def Memory.shownLeaf (memory : Memory) (position : Nat) : Commitment :=
  memory.leaf position ++
    merkleProof "Memory merkle tree:" memory.leafCommitment memoryHeight position

/--
The leaves of a memory that hold the `size` bytes from `address` on, for a `size` up to 8. The
proof of the second leaf is for the memory `after` the bytes in the first leaf have been written,
or for the same memory if they are only read.
-/
def Memory.shownBytes (memory after : Memory) (address size : Nat) : Commitment :=
  -- The leaves that hold the first byte and the last one.
  let first := address / 32
  let last := (address + size - 1) / 32
  -- Nothing is read if the bytes go past the end of the memory.
  if memory.content.length < address + size then .raw []
  -- All the bytes are in one leaf.
  else if first = last then memory.shownLeaf first
  -- They are in two leaves.
  else memory.shownLeaf first ++ memory.leaf last ++
    merkleProof "Memory merkle tree:" after.leafCommitment memoryHeight last

/--
The word of a memory at `address` with its proof, or nothing if there is no such word.
-/
def Memory.shownWord (memory : Memory) (address : Nat) : Commitment :=
  if (memory.readWord address).isSome then memory.shownLeaf (address / 32) else .raw []

/--
A variable with the proof that it is number `index` of these.
-/
def shownVariable (values : List Value) (index : Nat) : Commitment :=
  join (values[index]?.toList.map Value.encoding) ++
    listProof "Value merkle tree:" (values.map Value.commitment) index

/--
What shows that the last module is the last one: the module, its number, and its proof; and, if the
Merkle tree has room for more modules, the proof that the next position is unused.
-/
def shownLastModule (modules : List Module) : Commitment :=
  -- The number of the last module.
  let last := modules.length - 1
  match modules.getLast? with
  -- There is always a module, the one that is running.
  | none => .raw []
  -- The module, its number and its proof, and the proof of the next position.
  | some module =>
    module.encoding module.memory.encoding ++ number 4 last ++
      listProof "Module merkle tree:" (modules.map Module.commitment) last ++
      -- A full tree has as many leaves as a power of two.
      if 2 ^ Nat.clog 2 modules.length = modules.length then .raw []
      else listProof "Module merkle tree:" (modules.map Module.commitment) modules.length

/--
What an indirect call shows of the table with this number and of its entry `index`.
-/
def shownEntry (module : Module) (tableNumber index : Nat) (type : FunctionType) : Commitment :=
  match module.tables[tableNumber]? with
  -- The program is not valid.
  | none => .raw []
  -- What the instruction names, then what the program has.
  | some table =>
    -- The table that the instruction names, and the type that it asks for.
    number 8 tableNumber ++ type.commitment ++
    -- The table, with the proof that it is in the module.
    table.encoding ++
    listProof "Table merkle tree:" (module.tables.map Table.commitment) tableNumber ++
    -- The entry.
    match table.elements[index]? with
    -- There is no such entry.
    | none => .raw []
    -- Its type, its value and its proof.
    | some element =>
      element.type.commitment ++ element.value.encoding ++
        listProof "Table element merkle tree:" (table.elements.map TableElement.commitment) index

/--
What shows the threads below the newest cothread, for a stack that `hash` gives the hash of: that of
the next cothread, and those of the others.
-/
def shownBelow (cothreads : List Thread) (hash : Thread → Commitment) : Commitment :=
  ((cothreads.tail.map hash).headD absentHash) ++
    stackHash "cothread:" (cothreads.tail.tail.map hash)

/--
The number in the value `depth` below the top of a stack, for an integer of 32 bits.
-/
def integerAt (values : List Value) (depth : Nat) : Nat :=
  match values[depth]? with
  | some (.i32 x) => x.toNat
  -- The program is not valid.
  | _ => 0

/--
What an instruction shows, besides the machine, the module and the instruction.

`blobProof` is what the point evaluation precompile checks when a blob is read: its hash, the point
of the word that is read, that word, the KZG commitment to the blob and the KZG proof.
-/
def Instruction.shown (state : Running) (module : Module) (supply : Supply) (blobProof : Bytes) :
    Instruction → Commitment
  -- The local variable that is read or changed.
  | .local_get index | .local_set index =>
    shownVariable (state.active.frames.head?.elim [] Frame.locals) index.toNat
  -- The global variable that is read or changed.
  | .global_get index | .global_set index => shownVariable module.globals index.toNat
  -- The bytes of memory that are read.
  | .load operation offset =>
    module.memory.shownBytes module.memory (offset.toNat + integerAt state.active.values 0)
      operation.size
  -- The bytes of memory that are changed. The address lies below the value.
  | .store operation offset =>
    let address := offset.toNat + integerAt state.active.values 1
    let bytes := (state.active.values.head?.bind operation.bytes).getD []
    module.memory.shownBytes ((module.memory.write address bytes).getD module.memory) address
      bytes.length
  -- The entry of the table.
  | .call_indirect number type =>
    shownEntry module number.toNat (integerAt state.active.values 0) type
  -- The module that is called.
  | .cross_module_internal_call _ =>
    let called := integerAt state.active.values 0
    match state.modules[called]? with
    -- The program is not valid.
    | none => .raw []
    -- The module, with the proof that it has this number.
    | some target => shownModule state.modules called target
  -- The global state, and the word of memory that is read or changed.
  | .get_global_state_bytes32 | .set_global_state_bytes32 =>
    state.globalState.encoding ++ module.memory.shownWord (integerAt state.active.values 0)
  -- The global state.
  | .get_global_state_u64 | .set_global_state_u64 => state.globalState.encoding
  -- The word of memory, a zero byte, and the preimage or, for a blob, the proof of the word.
  | .read_preimage kind =>
    module.memory.shownWord (integerAt state.active.values 1) ++ number 1 0 ++
      match kind, supply with
      -- What the precompile checks.
      | .versionedHash, _ => .raw blobProof
      -- The whole preimage.
      | _, .preimage content => .raw content
      -- The preimage is not supplied.
      | _, _ => .raw []
  -- The word of memory, a zero byte, and the message.
  | .read_inbox_message _ =>
    module.memory.shownWord (integerAt state.active.values 1) ++ number 1 0 ++
      match supply with
      -- The whole message.
      | .message _ _ content => .raw content
      -- The message is not supplied.
      | _ => .raw []
  -- The word of memory with the hash of the module, and the end of the list of modules.
  | .link_module =>
    module.memory.shownWord (integerAt state.active.values 0) ++ shownLastModule state.modules
  -- The end of the list of modules.
  | .unlink_module => shownLastModule state.modules
  -- The cothreads that stay.
  | .pop_cothread =>
    shownBelow state.cothreads Thread.valuesHash ++ shownBelow state.cothreads Thread.framesHash
  -- The other instructions need nothing more.
  | _ => .raw []

/--
A machine that has stopped, as the verifiers read it. Its commitment does not cover its stacks nor
the place in the program, and zeros stand for them here.
-/
def shownStopped (status : Nat) (globalState : GlobalState) : Commitment :=
  number 1 status ++
  -- The stacks.
  .raw (List.replicate 289 0) ++
  -- The commitment to the global state.
  globalState.commitment ++
  -- The place in the program, the place to go on after a failure, and the root of the modules.
  .raw (List.replicate 76 0) ++
  -- The global state is shown too, since a program that has finished may start again.
  globalState.encoding

/--
The proof bytes for step number `step` of a dispute.
-/
def Machine.witness (step : Nat) (supply : Supply) (blobProof : Bytes) : Machine → Commitment
  -- For a machine that has finished they show this and its global state.
  | .finished globalState => shownStopped 1 globalState
  -- They do the same for one that has failed.
  | .errored globalState => shownStopped 2 globalState
  -- For a running machine they show the machine, the module, the instruction and what it needs.
  | .running state =>
    match state.modules[state.pc.module.toNat]?, state.instruction with
    | some module, some instruction =>
      state.shown ++
        -- At the last step a program fails whatever its instruction is, so the machine is enough.
        if step = lastStep then .raw []
        else shownModule state.modules state.pc.module.toNat module ++
          shownInstruction state.pc module ++ instruction.shown state module supply blobProof
    -- The program is not valid.
    | _, _ => state.shown

end Blanc.Nitro
