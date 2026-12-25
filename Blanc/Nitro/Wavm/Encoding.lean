import Blanc.Nitro.Wavm.Commitment
import Blanc.Nitro.Wavm.Machine

/-!
# The commitment to a machine

The 32 bytes that stand for a whole machine in an Arbitrum dispute.

Sources: `value.rs`, `wavm.rs`, `memory.rs` and `machine.rs` in `arbitrator/prover/src` of Nitro
`v3.6.2`, and `machine.rs` of `v3.13.0` for a machine that failed. The earlier version leaves the
global state out of that hash; the contracts on Ethereum and the later version put it in.
-/

namespace Blanc.Nitro

open Jaune

/--
The bytes of `value` as a number of `size` bytes, the most significant first.
-/
def number (size value : Nat) : Commitment := .raw (bigEndian size value)

/--
The 32 bytes of a hash that is already worked out.
-/
def word (hash : Hash32) : Commitment := .raw hash.toBytes

/--
Thirty-two bytes with every bit set. Nitro uses them where there is no cothread, and where there
is no place to go on after a failure.
-/
def absentHash : Commitment := .raw (List.replicate 32 255)

/--
The number of a type.
-/
def ValueType.number : ValueType → Nat
  | .i32 => 0
  | .i64 => 1
  | .f32 => 2
  | .f64 => 3
  | .refNull => 4
  | .funcRef => 5
  | .internalRef => 6

/--
The byte that stands for a type.
-/
def ValueType.byte (type : ValueType) : Commitment := .raw [type.number.toUInt8]

/--
A place in the program as one number: the module, the function and the instruction, 32 bits each.
-/
def ProgramCounter.number (pc : ProgramCounter) : Nat :=
  pc.module.toNat * 2 ^ 64 + pc.function.toNat * 2 ^ 32 + pc.instruction.toNat

/--
The type of a value.
-/
def Value.type : Value → ValueType
  | .i32 _ => .i32
  | .i64 _ => .i64
  | .f32 _ => .f32
  | .f64 _ => .f64
  | .refNull => .refNull
  | .funcRef _ => .funcRef
  | .internalRef _ => .internalRef

/--
The content of a value as a number.
-/
def Value.content : Value → Nat
  | .i32 x => x.toNat
  | .i64 x => x.toNat
  | .f32 bits => bits.toNat
  | .f64 bits => bits.toNat
  | .refNull => 0
  | .funcRef function => function.toNat
  | .internalRef pc => pc.number

/--
A value in 33 bytes: its type and its content.
-/
def Value.encoding (value : Value) : Commitment := value.type.byte ++ number 32 value.content

/--
The commitment to a value.
-/
def Value.commitment (value : Value) : Commitment := .keccak ("Value:" ++ value.encoding)

/--
The root of a list of variables, local or global.
-/
def variablesRoot (values : List Value) : Commitment :=
  merkleRoot "Value merkle tree:" (values.map Value.commitment)

/--
The value that a local variable of this type starts with: zero, or the reference to nothing.
-/
def ValueType.initial : ValueType → Value
  | .i32 => .i32 0
  | .i64 => .i64 0
  | .f32 => .f32 0
  | .f64 => .f64 0
  | .refNull | .funcRef | .internalRef => .refNull

/--
The commitment to the type of a function: how many arguments it takes and their types, then the
same for the results.
-/
def FunctionType.commitment (type : FunctionType) : Commitment :=
  .keccak ("Function type:" ++
    -- The arguments.
    number 32 type.inputs.length ++ join (type.inputs.map ValueType.byte) ++
    -- The results.
    number 32 type.outputs.length ++ join (type.outputs.map ValueType.byte))

/--
The number that a comparison adds to the first opcode of the comparisons.
-/
def Comparison.number : Comparison → Nat
  | .eq => 0
  | .ne => 1
  | .lt_s => 2
  | .lt_u => 3
  | .gt_s => 4
  | .gt_u => 5
  | .le_s => 6
  | .le_u => 7
  | .ge_s => 8
  | .ge_u => 9

/--
The number that a bit count adds to the first opcode of the bit counts.
-/
def BitCount.number : BitCount → Nat
  | .clz => 0
  | .ctz => 1
  | .popcnt => 2

/--
The number that an operation on two integers adds to the first opcode of these operations.
-/
def Arithmetic.number : Arithmetic → Nat
  | .add => 0
  | .sub => 1
  | .mul => 2
  | .div_s => 3
  | .div_u => 4
  | .rem_s => 5
  | .rem_u => 6
  | .and => 7
  | .or => 8
  | .xor => 9
  | .shl => 10
  | .shr_s => 11
  | .shr_u => 12
  | .rotl => 13
  | .rotr => 14

/--
The opcode of a conversion.
-/
def Conversion.opcode : Conversion → Nat
  | .i32_wrap_i64 => 0xa7
  | .i64_extend_i32_s => 0xac
  | .i64_extend_i32_u => 0xad
  | .i32_reinterpret_f32 => 0xbc
  | .i64_reinterpret_f64 => 0xbd
  | .f32_reinterpret_i32 => 0xbe
  | .f64_reinterpret_i64 => 0xbf
  | .i32_extend8_s => 0xc0
  | .i32_extend16_s => 0xc1
  | .i64_extend8_s => 0xc2
  | .i64_extend16_s => 0xc3
  | .i64_extend32_s => 0xc4

/--
The opcode of a read of memory.
-/
def Load.opcode : Load → Nat
  | .i32_load => 0x28
  | .i64_load => 0x29
  | .f32_load => 0x2a
  | .f64_load => 0x2b
  | .i32_load8_s => 0x2c
  | .i32_load8_u => 0x2d
  | .i32_load16_s => 0x2e
  | .i32_load16_u => 0x2f
  | .i64_load8_s => 0x30
  | .i64_load8_u => 0x31
  | .i64_load16_s => 0x32
  | .i64_load16_u => 0x33
  | .i64_load32_s => 0x34
  | .i64_load32_u => 0x35

/--
The opcode of a write of memory.
-/
def Store.opcode : Store → Nat
  | .i32_store => 0x36
  | .i64_store => 0x37
  | .f32_store => 0x38
  | .f64_store => 0x39
  | .i32_store8 => 0x3a
  | .i32_store16 => 0x3b
  | .i64_store8 => 0x3c
  | .i64_store16 => 0x3d
  | .i64_store32 => 0x3e

/--
The number of a kind of preimage.
-/
def PreimageKind.number : PreimageKind → Nat
  | .keccak256 => 0
  | .sha256 => 1
  | .versionedHash => 2

/--
The number of an inbox.
-/
def Inbox.number : Inbox → Nat
  | .sequencer => 0
  | .delayed => 1

/--
The opcode of an instruction. WebAssembly's own instructions keep its opcodes, and those that WAVM
adds are numbered from `0x8000` on.
-/
def Instruction.opcode : Instruction → Nat
  | .unreachable => 0x00
  | .nop => 0x01
  | .return => 0x0f
  | .call _ => 0x10
  | .call_indirect _ _ => 0x11
  | .drop => 0x1a
  | .select => 0x1b
  | .local_get _ => 0x20
  | .local_set _ => 0x21
  | .global_get _ => 0x23
  | .global_set _ => 0x24
  | .load operation _ => operation.opcode
  | .store operation _ => operation.opcode
  | .memory_size => 0x3f
  | .memory_grow => 0x40
  | .i32_const _ => 0x41
  | .i64_const _ => 0x42
  | .f32_const _ => 0x43
  | .f64_const _ => 0x44
  | .eqz .w32 => 0x45
  | .compare .w32 operation => 0x46 + operation.number
  | .eqz .w64 => 0x50
  | .compare .w64 operation => 0x51 + operation.number
  | .count .w32 operation => 0x67 + operation.number
  | .compute .w32 operation => 0x6a + operation.number
  | .count .w64 operation => 0x79 + operation.number
  | .compute .w64 operation => 0x7c + operation.number
  | .convert operation => operation.opcode
  | .init_frame _ => 0x8002
  | .jump _ => 0x8003
  | .jump_if _ => 0x8004
  | .move_to_internal => 0x8005
  | .move_from_internal => 0x8006
  | .dup => 0x8008
  | .cross_module_call _ _ => 0x8009
  | .caller_module_internal_call _ => 0x800a
  | .cross_module_forward _ _ => 0x800b
  | .cross_module_internal_call _ => 0x800c
  | .get_global_state_bytes32 => 0x8010
  | .set_global_state_bytes32 => 0x8011
  | .get_global_state_u64 => 0x8012
  | .set_global_state_u64 => 0x8013
  | .read_preimage _ => 0x8020
  | .read_inbox_message _ => 0x8021
  | .halt_and_set_finished => 0x8022
  | .link_module => 0x8023
  | .unlink_module => 0x8024
  | .new_cothread => 0x8030
  | .pop_cothread => 0x8031
  | .switch_thread _ => 0x8032

/--
The argument of an instruction, in 32 bytes.
-/
def Instruction.argument : Instruction → Commitment
  -- The number of a function, a variable or an instruction is the argument itself, and so are an
  -- offset and a constant.
  | .call x | .local_get x | .local_set x | .global_get x | .global_set x | .jump x | .jump_if x
  | .cross_module_internal_call x | .caller_module_internal_call x | .switch_thread x
  | .i32_const x | .f32_const x => number 32 x.toNat
  -- So is a number of 64 bits.
  | .load _ x | .store _ x | .i64_const x | .f64_const x => number 32 x.toNat
  -- The number of a module comes in front of the number of the function in it, 32 bits each.
  | .cross_module_call module function | .cross_module_forward module function =>
    number 32 (module.toNat * 2 ^ 32 + function.toNat)
  -- The table and the type of the function are given by a hash.
  | .call_indirect table type =>
    .keccak ("Call indirect:" ++ number 8 table.toNat ++ type.commitment)
  -- The local variables are given by the root of their first values.
  | .init_frame locals => variablesRoot (locals.map ValueType.initial)
  -- The kind of the preimage to read is given by its number.
  | .read_preimage kind => number 32 kind.number
  -- So is the inbox to read from.
  | .read_inbox_message inbox => number 32 inbox.number
  -- The other instructions take no argument, and zero stands in its place.
  | _ => number 32 0

/--
An instruction in 34 bytes: its opcode and its argument.
-/
def Instruction.encoding (instruction : Instruction) : Commitment :=
  number 2 instruction.opcode ++ instruction.argument

/--
How many instructions of a function share a leaf of its Merkle tree.
-/
def chunkSize : Nat := 64

/--
The instructions in leaf `position` of the Merkle tree of a function, after a byte that says how
many they are.
-/
def Function.chunk (code : Function) (position : Nat) : Commitment :=
  -- The instructions. The last leaf may have fewer of them than the others.
  let instructions := (code.drop (chunkSize * position)).take chunkSize
  number 1 instructions.length ++ join (instructions.map Instruction.encoding)

/--
The commitment to the instructions in leaf `position`.
-/
def Function.chunkCommitment (code : Function) (position : Nat) : Commitment :=
  .keccak ("Instructions:" ++ code.chunk position)

/--
The leaves of the Merkle tree of a function.
-/
def Function.chunks (code : Function) : List Commitment :=
  -- As many as it takes to hold all the instructions.
  (List.range ((code.length + chunkSize - 1) / chunkSize)).map code.chunkCommitment

/--
The commitment to a function.
-/
def Function.commitment (code : Function) : Commitment :=
  .keccak ("Function:" ++ merkleRoot "Instruction merkle tree:" code.chunks)

/--
The 32 bytes of a memory from address `32 * position` on. There are zeros where the memory has
ended.
-/
def Memory.leaf (memory : Memory) (position : Nat) : Commitment :=
  .raw (memory.content.sliceD (32 * position) 32 0)

/--
The commitment to these 32 bytes.
-/
def Memory.leafCommitment (memory : Memory) (position : Nat) : Commitment :=
  .keccak ("Memory leaf:" ++ memory.leaf position)

/--
The height of the Merkle tree of a memory. It has room for `2 ^ 27` leaves of 32 bytes, which is
`2 ^ 32` bytes, whatever the size of the memory.
-/
def memoryHeight : Nat := 27

/--
A memory in 48 bytes: its size in bytes, its largest number of pages, and the root of its content.
-/
def Memory.encoding (memory : Memory) : Commitment :=
  number 8 memory.content.length ++ number 8 memory.maxPages.toNat ++
    merkleNode "Memory merkle tree:" memory.leafCommitment memoryHeight 0

/--
The commitment to a memory.
-/
def Memory.commitment (memory : Memory) : Commitment := .keccak ("Memory:" ++ memory.encoding)

/--
The commitment to an entry of a table: the type of the function and the reference to it.
-/
def TableElement.commitment (element : TableElement) : Commitment :=
  .keccak ("Table element:" ++ element.type.commitment ++ element.value.commitment)

/--
A table in 41 bytes: the type of its entries, how many they are, and their root.
-/
def Table.encoding (table : Table) : Commitment :=
  table.type.byte ++ number 8 table.elements.length ++
    merkleRoot "Table element merkle tree:" (table.elements.map TableElement.commitment)

/--
The commitment to a table.
-/
def Table.commitment (table : Table) : Commitment := .keccak ("Table:" ++ table.encoding)

/--
What stands for the parts of a module, one after the other, with the given hash or bytes in the
place of its memory.
-/
def Module.encoding (module : Module) (memory : Commitment) : Commitment :=
  -- The global variables.
  variablesRoot module.globals ++
  -- The memory.
  memory ++
  -- The tables.
  merkleRoot "Table merkle tree:" (module.tables.map Table.commitment) ++
  -- The functions.
  merkleRoot "Function merkle tree:" (module.functions.map Function.commitment) ++
  -- The word that keeps two modules with the same content apart.
  word module.extraHash ++
  -- The number of the first internal function.
  number 4 module.internalsOffset.toNat

/--
The commitment to a module.
-/
def Module.commitment (module : Module) : Commitment :=
  .keccak ("Module:" ++ module.encoding module.memory.commitment)

/--
The root of the modules of a program.
-/
def modulesRoot (modules : List Module) : Commitment :=
  merkleRoot "Module merkle tree:" (modules.map Module.commitment)

/--
What stands for the parts of a frame, with the given hash or bytes in the place of the reference to
where to go on when the function is left.
-/
def Frame.encoding (frame : Frame) (returnTo : Commitment) : Commitment :=
  returnTo ++
  -- The local variables.
  variablesRoot frame.locals ++
  -- The module that called, and the number of its first internal function.
  number 4 frame.callerModule.toNat ++ number 4 frame.callerModuleInternals.toNat

/--
The commitment to a frame.
-/
def Frame.commitment (frame : Frame) : Commitment :=
  .keccak ("Stack frame:" ++ frame.encoding frame.returnTo.commitment)

/--
The commitment to a stack of values.
-/
def valuesHash (values : List Value) : Commitment :=
  stackHash "Value stack:" (values.map Value.commitment)

/--
The commitment to the values of a thread.
-/
def Thread.valuesHash (thread : Thread) : Commitment := Nitro.valuesHash thread.values

/--
The commitment to the frames of a thread.
-/
def Thread.framesHash (thread : Thread) : Commitment :=
  stackHash "Stack frame stack:" (thread.frames.map Frame.commitment)

/--
The commitment to one stack of every thread, given by its hash: that of the main thread, that of
the newest cothread, and those of the other cothreads.
-/
def threadsHash (main : Commitment) (cothreads : List Commitment) : Commitment :=
  .keccak ("multistack:" ++ main ++ cothreads.headD absentHash ++
    -- The other cothreads are hashed as a stack, the newer ones on top.
    stackHash "cothread:" cothreads.tail)

/--
A global state in 80 bytes: its two hashes and the two positions in the inbox.
-/
def GlobalState.encoding (state : GlobalState) : Commitment :=
  word state.blockHash ++ word state.sendRoot ++
    number 8 state.inboxPosition.toNat ++ number 8 state.positionInMessage.toNat

/--
The commitment to a global state.
-/
def GlobalState.commitment (state : GlobalState) : Commitment :=
  .keccak ("Global state:" ++ state.encoding)

/--
The 32 bytes for the place where the main thread goes on if a cothread fails.
-/
def recoveryWord : (recovery : Option ProgramCounter) → Commitment
  -- No cothread is running.
  | none => absentHash
  -- The place is written as one number.
  | some pc => number 32 pc.number

/--
The commitments to the stacks of a running machine, one after the other.
-/
def Running.stackHashes (state : Running) : Commitment :=
  -- The values of the threads.
  threadsHash state.main.valuesHash (state.cothreads.map Thread.valuesHash) ++
  -- The internal stack.
  valuesHash state.internalStack ++
  -- The frames of the threads.
  threadsHash state.main.framesHash (state.cothreads.map Thread.framesHash)

/--
What stands for the parts of a running machine other than its stacks, one after the other.
-/
def Running.rest (state : Running) : Commitment :=
  -- The global state.
  state.globalState.commitment ++
  -- The place of the next instruction, in 12 bytes.
  number 12 state.pc.number ++
  -- Where the main thread goes on if a cothread fails, if one is running.
  recoveryWord state.recovery ++
  -- The modules.
  modulesRoot state.modules

/--
The commitment to a machine.
-/
def Machine.commitment : Machine → Commitment
  -- That of a running machine covers everything there is.
  | .running state => .keccak ("Machine running:" ++ state.stackHashes ++ state.rest)
  -- That of a machine that has finished covers this and its global state.
  | .finished globalState => .keccak ("Machine finished:" ++ globalState.commitment)
  -- So does that of a machine that has failed.
  | .errored globalState => .keccak ("Machine errored:" ++ globalState.commitment)

end Blanc.Nitro
