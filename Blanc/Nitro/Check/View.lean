import Blanc.Nitro.Check.Reading

/-!
# What a proof shows of a machine

A view holds what the programs keep of a machine: the values and the frame that the proof shows, and
hashes in the place of everything else. Nothing in it need make sense: a value is a type byte and
any 256 bits.
-/

namespace Blanc.Nitro.Check

open Jaune

/-- A value as a proof writes it. Deployed: `struct Value`. Native: 33 bytes in memory. -/
structure RawValue where
  /-- The number of the type. -/
  type : UInt8
  /-- The content. -/
  content : Hash32
  deriving DecidableEq

/-- A value as a program writes it. -/
def raw (value : Value) : RawValue := ⟨value.type.number.toUInt8, value.content.toU256⟩

/-- The 33 bytes of a value. -/
def RawValue.encoding (value : RawValue) : Commitment := .raw [value.type] ++ word value.content

/-- Deployed: `ValueLib.hash`. Native: `value.hash`, `proof.value`. -/
def RawValue.commitment (value : RawValue) : Commitment := .keccak ("Value:" ++ value.encoding)

/-- An integer of the given width, if the value is one. Deployed: `assumeI32`, `assumeI64`.
Native: the checks in `pop.int`. -/
def RawValue.integer (width : Width) (value : RawValue) : Option (BitVec width.bits) :=
  let type := match width with | .w32 => 0 | .w64 => 1
  if value.type = type ∧ value.content.toNat < 2 ^ width.bits then
    some (.ofNat width.bits value.content.toNat)
  else none

/-- A stack of values. Deployed: `struct ValueStack`. Native: from `vbase` to `vsp`, or from `ibase`
to `isp`. -/
structure Window where
  /-- The values shown, the top first. The programs keep them in the other order. -/
  shown : List RawValue
  /-- The hash of the values below. -/
  below : Hash32

/-- Deployed: `ValueStackLib.hash`. Native: `stack.hash`. -/
def Window.commitment (window : Window) : Commitment :=
  stackOn "Value stack:" (word window.below) (window.shown.map RawValue.commitment)

/-- A frame. Deployed: `struct StackFrame`. Native: 106 bytes from `frame` on. -/
structure RawFrame where
  /-- Where to return to. -/
  returnTo : RawValue
  /-- The root of the local variables. -/
  locals : Hash32
  /-- The module that called. -/
  callerModule : Index
  /-- The number of its first internal function. -/
  callerInternals : Index

/-- Deployed: `StackFrameLib.hash(StackFrame)`. Native: the first hash in `frame.digest`. -/
def RawFrame.commitment (frame : RawFrame) : Commitment :=
  .keccak ("Stack frame:" ++ (frame.returnTo.commitment ++ word frame.locals ++
    number 4 frame.callerModule.toNat ++ number 4 frame.callerInternals.toNat))

/-- A stack of frames. Deployed: `struct StackFrameWindow`. Native: `noFrame` and `chain`. -/
structure Frames where
  /-- The innermost frame, if it is shown. -/
  top : Option RawFrame
  /-- The hash of the frames below. -/
  below : Hash32

/-- Deployed: `StackFrameLib.hash(StackFrameWindow)`. Native: `frame.digest`. -/
def Frames.commitment (frames : Frames) : Commitment :=
  stackOn "Stack frame stack:" (word frames.below) (frames.top.toList.map RawFrame.commitment)

/-- A stack of the threads that do not run. Deployed: `struct MultiStack`. Native: `valueMulti`,
`frameMulti`. -/
structure Others where
  /-- The hash for the main thread if a cothread runs, and for the newest cothread otherwise. It
  is `absent` if there is none. -/
  inactive : Hash32
  /-- The hash for the other cothreads. -/
  rest : Hash32
  deriving DecidableEq

/-- The hash for all threads, from that of the one that runs. Deployed: `MultiStackLib.hash`.
Native: `multistack`. -/
def Others.commitment (others : Others) (active : Commitment) (inCothread : Bool) :
    Option Commitment :=
  if active.bytes = absent.toBytes ∨ (inCothread ∧ others.inactive = absent) then none
  else if inCothread then
    some (.keccak ("multistack:" ++ word others.inactive ++ active ++ word others.rest))
  else some (.keccak ("multistack:" ++ active ++ word others.inactive ++ word others.rest))

/-- A running machine. Deployed: `struct Machine`. Native: the memory from `global` to `frame`. -/
structure View where
  /-- The values of the thread that runs. -/
  values : Window
  /-- The values of the other threads. -/
  otherValues : Others
  /-- The internal stack. -/
  internal : Window
  /-- The frames of the thread that runs. -/
  frames : Frames
  /-- The frames of the other threads. -/
  otherFrames : Others
  /-- The hash of the global state. -/
  globalState : Hash32
  /-- The place of the next instruction. -/
  pc : ProgramCounter
  /-- The place to go on after a failure, or `absent`. -/
  recovery : Hash32
  /-- The root of the modules. -/
  modules : Hash32

/-- Deployed: `MachineLib.hash` for `RUNNING`. Native: `running` and `machine.hash`. -/
def View.commitment (view : View) : Option Commitment := do
  let inCothread : Bool := view.recovery ≠ absent
  let values ← view.otherValues.commitment view.values.commitment inCothread
  let frames ← view.otherFrames.commitment view.frames.commitment inCothread
  return .keccak ("Machine running:" ++ (values ++ view.internal.commitment ++ frames) ++
    (word view.globalState ++ number 12 view.pc.number ++ word view.recovery ++ word view.modules))

/-- Deployed: `MachineLib.hash` for `FINISHED` and `ERRORED`. Native: `halted`, `halt.end`. -/
def stopped (tag : String) (globalState : Hash32) : Commitment := .keccak (tag ++ word globalState)

/-- A module. Deployed: `struct Module`. Native: the memory from `size` to `internals`. -/
structure ModuleView where
  /-- The root of the global variables. -/
  globals : Hash32
  /-- The size of the memory in bytes. -/
  size : BitVec 64
  /-- The largest number of pages of the memory. -/
  maxPages : BitVec 64
  /-- The root of the memory. -/
  memory : Hash32
  /-- The root of the tables. -/
  tables : Hash32
  /-- The root of the functions. -/
  functions : Hash32
  /-- The word that keeps modules apart. -/
  extra : Hash32
  /-- The number of the first internal function. -/
  internals : Index

/-- Deployed: `ModuleLib.hash`, `ModuleMemoryCompactLib.hash`. Native: `module.root`. -/
def ModuleView.commitment (module : ModuleView) : Commitment :=
  let memory : Commitment := .keccak ("Memory:" ++
    (number 8 module.size.toNat ++ number 8 module.maxPages.toNat ++ word module.memory))
  .keccak ("Module:" ++ (word module.globals ++ memory ++ word module.tables ++
    word module.functions ++ word module.extra ++ number 4 module.internals.toNat))

/-- An instruction. Deployed: `struct Instruction`. -/
structure RawInstruction where
  /-- The opcode, below `2 ^ 16`. -/
  opcode : Nat
  /-- The argument. -/
  argument : Hash32

/-- The 34 bytes of an instruction. -/
def RawInstruction.encoding (instruction : RawInstruction) : Commitment :=
  number 2 instruction.opcode ++ word instruction.argument

/-- The hash of some instructions. Deployed: `Instructions.hash`. Native: the first hash in
`module`, of the bytes as they are in the proof. -/
def chunkCommitment (code : List RawInstruction) : Commitment :=
  .keccak ("Instructions:" ++ (number 1 code.length ++ join (code.map RawInstruction.encoding)))

namespace Reading

/-- Deployed: `Deserialize.value`. Native: the copy in `read.stack` or `proof.value`, and the check
of the type in `value.end`. -/
def value : Reading RawValue := do
  let type ← number 1
  require (type ≤ 6)
  return ⟨type.toUInt8, ← word⟩

/-- Deployed: `Deserialize.valueStack`. Native: `read.stack`. -/
def window : Reading Window := do
  let below ← word
  let count ← number 32
  counted count
  return ⟨(← many value count).reverse, below⟩

/-- Deployed: `Deserialize.multiStack`. Native: a copy in `prove`. -/
def others : Reading Others := return ⟨← word, ← word⟩

/-- Deployed: `Deserialize.stackFrame`. Native: a copy in `prove`. -/
def frame : Reading RawFrame := return ⟨← value, ← word, ← index, ← index⟩

/-- Deployed: `Deserialize.stackFrameWindow`. Native: a copy in `prove`. -/
def frames : Reading Frames := do
  let below ← word
  if (← number 1) = 0 then return ⟨none, below⟩
  return ⟨some (← frame), below⟩

/-- A machine without its status. Deployed: `Deserialize.machine`. Native: `prove`. -/
def view : Reading View := do
  let values ← window
  let otherValues ← others
  let internal ← window
  let frames ← frames
  let otherFrames ← others
  let globalState ← word
  let pc := ⟨← index, ← index, ← index⟩
  let recovery ← word
  let modules ← word
  return { values, otherValues, internal, frames, otherFrames, globalState, pc, recovery, modules }

/-- Deployed: `Deserialize.module`. Native: the copies in `module.prove`. -/
def module : Reading ModuleView := do
  let globals ← word
  let size ← number 8
  let maxPages ← number 8
  let memory ← word
  let tables ← word
  let functions ← word
  let extra ← word
  let internals ← index
  return { globals, size := .ofNat 64 size, maxPages := .ofNat 64 maxPages, memory, tables,
           functions, extra, internals }

/-- Deployed: `Deserialize.instructions`. Native: the copy in `module`. -/
def instructions : Reading (List RawInstruction) := do
  let count ← number 1
  many (return ⟨← number 2, ← word⟩) count

/-- The global state with this hash. Deployed: `Deserialize.globalState` and the `require` after it.
Native: `state.open`. -/
def globalState (hash : Hash32) : Reading GlobalState := do
  let blockHash ← word
  let sendRoot ← word
  let inboxPosition ← number 8
  let positionInMessage ← number 8
  let state : GlobalState :=
    ⟨blockHash, sendRoot, .ofNat 64 inboxPosition, .ofNat 64 positionInMessage⟩
  compare state.commitment hash.toBytes
  return state

end Reading

end Blanc.Nitro.Check
