import Blanc.Nitro.Check.Operation
import Blanc.Nitro.Wavm.Step
import Blanc.Chain.PointEvaluationResult

/-!
# What the programs do for an instruction

`run` follows both programs where they agree, and it is written like `Instruction.execute`, so that
the two can be compared step by step. An instruction that fails throws `Halt.failure`: the deployed
provers set the status to `ERRORED` and return, and the native program goes to `trap`.
-/

namespace Blanc.Nitro.Check

open Jaune

/-- What does not depend on the proof. -/
structure Context where
  /-- The number of batches and the accumulators of the Bridge. The program in it is not used. -/
  setting : Setting
  /-- The root of the modules that the program starts with. -/
  start : Hash32
  /-- The content of the value pushed when a module gets the number `2 ^ 32`: zero in the deployed
  program and `2 ^ 32` in the native one. No machine has so many modules. -/
  full : Hash32

/-- What an instruction works on. -/
structure Shown where
  /-- The machine. -/
  view : View
  /-- The module that runs. -/
  module : ModuleView
  /-- The hashes next to the path to this module. -/
  modulePath : List Hash32
  /-- The rest of the proof. -/
  proof : Proof

/-- A part of an instruction. -/
abbrev Run := ExceptT Halt (StateT Shown Option)

/-- No hash is returned. -/
def refuse {α : Type} : Run α := liftM (none : Option α)

/-- No hash is returned unless this holds. -/
def require (holds : Prop) [Decidable holds] : Run Unit := if holds then pure () else refuse

/-- The value in `x`. No hash is returned if there is none. -/
def orRefuse {α : Type} : (x : Option α) → Run α
  | some value => pure value
  | none => refuse

/-- The instruction fails. Deployed: `mach.status = MachineStatus.ERRORED`. Native: `trap`. -/
def trap {α : Type} : Run α := throw .failure

/-- Read the proof. -/
def read {α : Type} (part : Reading α) : Run α := do
  let shown ← get
  let (value, proof) ← orRefuse (part.run shown.proof)
  set { shown with proof }
  return value

/-- Change the machine. -/
def modifyView (change : View → View) : Run Unit :=
  modify fun shown => { shown with view := change shown.view }

/-- Deployed: `ValueStackLib.push`. Native: `append.value`. -/
def push (value : RawValue) : Run Unit :=
  modifyView fun view =>
    { view with values := { view.values with shown := value :: view.values.shown } }

/-- Deployed: `ValueStackLib.pop`. Native: `pop`. -/
def pop : Run RawValue := do
  let view := (← get).view
  match view.values.shown with
  | [] => refuse
  | top :: rest =>
    modifyView fun view => { view with values := { view.values with shown := rest } }
    return top

/-- Deployed: `ValueStackLib.pop` with `assumeI32` or `assumeI64`. Native: `pop.int`. -/
def popInteger (width : Width) : Run (BitVec width.bits) := do
  orRefuse ((← pop).integer width)

/-- Push an integer. -/
def pushInteger : (width : Width) → (x : BitVec width.bits) → Run Unit
  | .w32, x => push (raw (.i32 x))
  | .w64, x => push (raw (.i64 x))

/-- Deployed: `StackFrameLib.peek`. Native: the test of `noFrame`. -/
def frame : Run RawFrame := do orRefuse (← get).view.frames.top

/-- The module that runs. -/
def module : Run ModuleView := return (← get).module

/-- Go on at another place. -/
def goTo (pc : ProgramCounter) : Run Unit := modifyView fun view => { view with pc }

/-- A sum of two numbers of 32 bits, checked. Native: `arith`. -/
def addIndex (a b : Index) : Run Index := do
  require (a.toNat + b.toNat < 2 ^ 32)
  return a + b

/-- An argument of 32 bits. Deployed: `BAD_CALL_DATA`, `BAD_CALLER_INTERNAL_CALL_DATA`. -/
def near (argument : Hash32) : Run Index := do
  require (argument.toNat < 2 ^ 32)
  return .ofNat 32 argument.toNat

/-- The low 32 bits of a word. -/
def low (argument : Hash32) : Index := .ofNat 32 argument.toNat

/-- Deployed: `createReturnValue` and the three pushes of a call. Native: `save`. -/
def pushCall (caller internals : Index) : Run Unit := do
  push (raw (.internalRef (← get).view.pc))
  push (raw (.i32 caller))
  push (raw (.i32 internals))

/-- Call a function on behalf of the caller. Native: `save.caller`, `call.near`, `forward`. -/
def callForCaller (module function : Index) : Run Unit := do
  let current ← frame
  pushCall current.callerModule current.callerInternals
  goTo ⟨module, function, 0⟩

/-- Work out the root of the modules after a change of the module that runs. Deployed: `updateRoot`
in `proveOneStep`, which does it also if nothing has changed. Native: `dirty`. -/
def setModule (changed : ModuleView) : Run Unit := do
  let shown ← get
  let root ← orRefuse (fold "Module merkle tree:" shown.view.pc.module.toNat changed.commitment
    shown.modulePath)
  set { shown with
    module := changed
    view := { shown.view with modules := root.digest }
    proof := { shown.proof with folds := shown.proof.folds + shown.modulePath.length } }

/-! ## Variables and memory -/

/-- The value of a variable, with its path. Deployed: `merkleProveGetValue`. Native: `value` up to
`WRONG_MERKLE_ROOT`. -/
def Reading.variable (root : Hash32) (index : Nat) : Reading (RawValue × List Hash32) := do
  let old ← value
  let path ← openLeaf "Value merkle tree:" index old.commitment root
  return (old, path)

/-- The root after a variable has changed. Deployed: `merkleProveSetValue`. Native:
`value.write`. -/
def variableRoot (index : Nat) (new : RawValue) (path : List Hash32) : Option Hash32 :=
  (fold "Value merkle tree:" index new.commitment path).map Commitment.digest

/-- The commitment to 32 bytes of memory. -/
def leafCommitment (content : Bytes) : Commitment := .keccak ("Memory leaf:" ++ .raw content)

/-- 32 bytes of memory, with their path. Deployed: `ModuleMemoryLib.proveLeaf`. Native:
`leaf.check`. -/
def Reading.leaf (root : Hash32) (position : Nat) : Reading (Bytes × List Hash32) := do
  let content ← take 32
  let path ← openLeaf "Memory merkle tree:" position (leafCommitment content) root
  return (content, path)

/-- The root of the memory after 32 bytes have changed. Deployed: `computeRootFromMemory`. Native:
`leaf.put`. -/
def Reading.putLeaf (position : Nat) (content : Bytes) (path : List Hash32) : Reading Hash32 := do
  let root ← orRefuse (fold "Memory merkle tree:" position (leafCommitment content) path)
  folded path.length
  note root
  return root.digest

/-- The `size` bytes from `address` on, for a size from 1 to 8. Deployed: `ModuleMemoryLib.load`.
Native: `access`, `load`, `next.leaf`. -/
def Reading.memory (root : Hash32) (address size : Nat) : Reading Bytes := do
  let first := address / 32
  let last := (address + size - 1) / 32
  let (content, _) ← leaf root first
  if first = last then return (content.drop (address % 32)).take size
  let (more, _) ← leaf root last
  return ((content ++ more).drop (address % 32)).take size

/-- The root after `bytes` have been written from `address` on, for 1 to 8 bytes. The second leaf
is shown in the memory with the first one changed. Deployed: the loop of `executeMemoryStore`.
Native: `write`. -/
def Reading.write (root : Hash32) (address : Nat) (bytes : Bytes) : Reading Hash32 := do
  let first := address / 32
  let last := (address + bytes.length - 1) / 32
  let offset := address % 32
  let (content, path) ← leaf root first
  let root ← putLeaf first
    (content.take offset ++ bytes.take (32 - offset) ++ content.drop (offset + bytes.length)) path
  if first = last then return root
  let (more, path) ← leaf root last
  putLeaf last (bytes.drop (32 - offset) ++ more.drop (offset + bytes.length - 32)) path

/-- Fail unless the 32 bytes at an address are a leaf of the memory. Deployed: `isValidLeaf` and the
same tests in the two reads. Native: `leaf.aligned`. -/
def requireLeaf (address : Nat) : Run Unit := do
  if (← module).size.toNat < address + 32 ∨ address % 32 ≠ 0 then trap

/-- Read 32 bytes of memory with their path. -/
def readLeaf (address : Nat) : Run (Bytes × List Hash32) := do
  requireLeaf address
  read (.leaf (← module).memory (address / 32))

/-- Replace 32 bytes of memory. -/
def writeLeaf (address : Nat) (content : Bytes) (path : List Hash32) : Run Unit := do
  let memory ← read (.putLeaf (address / 32) content path)
  setModule { ← module with memory }

/-- Write `piece` over the start of 32 bytes of memory and push its length. Deployed: the loop with
`setLeafByte`. Native: `slice.commit`. -/
def deliver (address : Nat) (content piece : Bytes) (path : List Hash32) : Run Unit := do
  writeLeaf address (piece ++ content.drop piece.length) path
  push (raw (.i32 (.ofNat 32 piece.length)))

/-- The type of the value that a write takes. -/
def storeType : Store → ValueType
  | .i32_store | .i32_store8 | .i32_store16 => .i32
  | .i64_store | .i64_store8 | .i64_store16 | .i64_store32 => .i64
  | .f32_store => .f32
  | .f64_store => .f64

/-- How many bytes a write puts into memory. -/
def storeSize : Store → Nat
  | .i32_store8 | .i64_store8 => 1
  | .i32_store16 | .i64_store16 => 2
  | .i32_store | .f32_store | .i64_store32 => 4
  | .i64_store | .f64_store => 8

/-- The number of pages. Only 32 bits of it are kept. -/
def ModuleView.pages (module : ModuleView) : BitVec 32 := .ofNat 32 (module.size.toNat / pageSize)

/-- The result of a conversion. Deployed: `executeI32WrapI64`, `executeI64ExtendI32`,
`executeExtendSameType`, `executeReinterpret`. Native: `resize`, `cast`. Only the first three look
at the bits above the width. -/
def converted (value : RawValue) : (operation : Conversion) → Option RawValue
  | .i32_wrap_i64 => (value.integer .w64).map fun x => raw (.i32 (x.setWidth 32))
  | .i64_extend_i32_s => (value.integer .w32).map fun x => raw (.i64 (x.signExtend 64))
  | .i64_extend_i32_u => (value.integer .w32).map fun x => raw (.i64 (x.setWidth 64))
  | .i32_reinterpret_f32 => if value.type = 2 then some ⟨0, value.content⟩ else none
  | .i64_reinterpret_f64 => if value.type = 3 then some ⟨1, value.content⟩ else none
  | .f32_reinterpret_i32 => if value.type = 0 then some ⟨2, value.content⟩ else none
  | .f64_reinterpret_i64 => if value.type = 1 then some ⟨3, value.content⟩ else none
  | .i32_extend8_s => if value.type = 0 then some (raw (.i32 ((low8 value).signExtend 32))) else none
  | .i32_extend16_s =>
    if value.type = 0 then some (raw (.i32 ((low16 value).signExtend 32))) else none
  | .i64_extend8_s => if value.type = 1 then some (raw (.i64 ((low8 value).signExtend 64))) else none
  | .i64_extend16_s =>
    if value.type = 1 then some (raw (.i64 ((low16 value).signExtend 64))) else none
  | .i64_extend32_s =>
    if value.type = 1 then some (raw (.i64 ((low value.content).signExtend 64))) else none
where
  /-- The low 8 bits. -/
  low8 (value : RawValue) : BitVec 8 := .ofNat 8 value.content.toNat
  /-- The low 16 bits. -/
  low16 (value : RawValue) : BitVec 16 := .ofNat 16 value.content.toNat

/-! ## Preimages and messages -/

/-- The low `size` bits of a number in the opposite order. -/
def reverseBits : (size value : Nat) → Nat
  | 0, _ => 0
  | size + 1, value => value % 2 * 2 ^ size + reverseBits size (value / 2)

/-- The point at which the polynomial of a blob gives the word at a byte offset. Deployed: the loop
for `bitReversedIndex` and `modExp256`. Native: `blob.bit`. -/
def pointOf (offset : Nat) : Nat :=
  _root_.Nat.powMod
    10238227357739495823651030575849232062558860180284477541189508159991286009131
    (2 ^ 20 * reverseBits 12 (offset / 32)) blsModulus

/-- Whether the point evaluation precompile accepts an input. See `pointAccepted_iff`. -/
def pointAccepted (input : Bytes) : Bool :=
  input.length = 192 &&
    kzgCommitmentToVersionedHash (Chain.PointEvaluation.commitment input) =
      Chain.PointEvaluation.versionedHash input &&
    match verifyKzgProof (Chain.PointEvaluation.commitment input) (Chain.PointEvaluation.z input)
      (Chain.PointEvaluation.y input) (Chain.PointEvaluation.proof input) with
    | .ok accepted => accepted
    | .error _ => false

/-- The check is that of the precompile in Jaune. -/
theorem pointAccepted_iff {input : Bytes} :
    pointAccepted input = true ↔ Chain.PointEvaluationAccepted input := by
  unfold pointAccepted
  constructor
  · intro accepted
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at accepted
    obtain ⟨⟨length, same⟩, verified⟩ := accepted
    refine ⟨length, same, ?_⟩
    split at verified
    · rename_i result
      rw [result, verified]
    · cases verified
  · rintro ⟨length, same, verified⟩
    rw [verified, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
    exact ⟨⟨length, same⟩, rfl⟩

/-- The bytes that a preimage read puts into memory, for the hash in `content`. Deployed: the three
cases of `executeReadPreImage`. Native: `keccak`, `sha256`, `digest`, `slice`, `blob`. An offset
past the end is refused here, unlike in the rule for a step. -/
def Reading.preimage (kind offset : Nat) (hash : Bytes) : Reading Bytes := do
  let bytes ← remaining
  match kind with
  | 0 =>
    compare (.keccak (.raw bytes)) hash
    require (offset ≤ bytes.length)
    return bytes.extract offset (offset + 32)
  | 1 =>
    require ((Bytes.sha256 bytes).toBytes = hash)
    modify fun proof => { proof with sha256 := bytes :: proof.sha256 }
    require (offset ≤ bytes.length)
    return bytes.extract offset (offset + 32)
  | 2 =>
    require (Chain.PointEvaluation.versionedHash bytes = hash)
    require (pointAccepted bytes)
    modify fun proof => { proof with points := bytes :: proof.points }
    if 4096 * 32 ≤ offset then return []
    require (Chain.PointEvaluation.z bytes = (pointOf offset).toU256.toBytes)
    return Chain.PointEvaluation.y bytes
  | _ => refuse

/-- The accumulators that a program asks the Bridge for to check a message: its own, that of the
message before it, and for a batch that of the last delayed message that the batch counts. -/
def questions (inbox : Inbox) (index : Nat) (content : Bytes) : List (Inbox × BitVec 64) :=
  let last (inbox : Inbox) : (count : Nat) → List (Inbox × BitVec 64)
    | 0 => []
    | before + 1 => [(inbox, .ofNat 64 before)]
  (inbox, .ofNat 64 index) :: last inbox index ++
    match inbox with
    | .sequencer => last .delayed (delayedCount content)
    | .delayed => []

/-- The bytes that a message read puts into memory. Deployed: `validateSequencerInbox`,
`validateDelayedInbox` and the loop after them. Native: `sequencer`, `delayed`, `message.slice`. -/
def Reading.message (setting : Setting) (inbox : Inbox) (index offset : Nat) : Reading Bytes := do
  let bytes ← remaining
  require (inbox.headerSize ≤ bytes.length)
  compare (setting.messageAccumulator index bytes inbox) (setting.accumulator inbox index).toBytes
  modify fun proof => { proof with questions := questions inbox index bytes ++ proof.questions }
  return bytes.extract offset (offset + 32)

/-! ## The list of modules -/

/-- Whether a number is a power of two. Deployed: `isPowerOfTwo`. -/
def powerOfTwo (value : Nat) : Bool := value ≠ 0 ∧ value &&& (value - 1) = 0

/-- The number of the last module and its path, and the path of the position after it, unless the
tree is full. Deployed: `proveLastLeaf`. Native: `last`, `unbalanced`. -/
def Reading.last (root : Hash32) : Reading (Nat × List Hash32 × Option (List Hash32)) := do
  let shown ← module
  let last ← number 4
  let path ← openLeaf "Module merkle tree:" last shown.commitment root
  if powerOfTwo (last + 1) then
    require (2 ^ path.length = last + 1)
    return (last, path, none)
  let next ← openLeaf "Module merkle tree:" (last + 1) zeroHash root
  return (last, path, some next)

/-- The root after a leaf is added to a full tree of the given height, where `zero` is the root of
an empty tree as high as the one that `added` is the root of. Deployed: `growToNewRoot`. Native:
`grow.tree`, `join.tree`. -/
def growTree (root : Hash32) : (height : Nat) → (added zero : Hash32) → Hash32
  | 0, added, _ => (node "Module merkle tree:" (word root) (word added)).digest
  | height + 1, added, zero =>
    growTree root height (node "Module merkle tree:" (word added) (word zero)).digest
      (node "Module merkle tree:" (word zero) (word zero)).digest

/-! ## Threads -/

/-- Put the hash of an empty stack in front of the others. Deployed: `MultiStackLib.pushNew`.
Native: `suspend`. -/
def Others.pushNew (others : Others) : Others :=
  ⟨0, if others.inactive = absent then others.rest
    else (Commitment.keccak ("cothread:" ++ word others.inactive ++ word others.rest)).digest⟩

/-- Take away the newest of the others. Deployed: `provePopCothread`. Native: `co.pop`. -/
def Reading.popOther (others : Others) : Reading Others := do
  let inactive ← word
  let rest ← word
  if inactive = absent then require (rest = 0 ∧ others.rest = 0)
  else compare (.keccak ("cothread:" ++ Nitro.word inactive ++ Nitro.word rest)) others.rest.toBytes
  return ⟨inactive, rest⟩

/-- Exchange the stacks of the thread that runs with the inactive ones, if there are any. Deployed:
`MachineLib.switchCoThreadStacks`. Native: `switch.stacks`. -/
def View.switch (view : View) : Option View :=
  if view.otherFrames.inactive = absent ∨ view.otherValues.inactive = absent then none
  else some { view with
    values := ⟨[], view.otherValues.inactive⟩
    otherValues := { view.otherValues with inactive := view.values.commitment.digest }
    frames := ⟨none, view.otherFrames.inactive⟩
    otherFrames := { view.otherFrames with inactive := view.frames.commitment.digest } }

/-- The place in the program that a number gives. Deployed: `MachineLib.setPcFromData`. Native:
`resume`. -/
def place (number : Nat) : ProgramCounter :=
  ⟨.ofNat 32 (number / 2 ^ 64), .ofNat 32 (number / 2 ^ 32), .ofNat 32 number⟩

/-! ## The instructions -/

/-- Go where a value says. Deployed: `MachineLib.setPc`. Native: `return`. -/
def goToValue (value : RawValue) : Run Unit := do
  if value.type = 6 ∧ value.content.toNat < 2 ^ 96 then goTo (place value.content.toNat) else trap

/-- What an indirect call shows of the table: the hash of the type that the instruction asks for,
the number of entries, and their root. Deployed: the first block of `executeCallIndirect`. Native:
`indirect` up to `BAD_TABLES_ROOT`. -/
def Reading.table (argument tables : Hash32) : Reading (Hash32 × Nat × Hash32) := do
  let table ← number 8
  let type ← word
  let kind ← take 1
  let size ← number 8
  let elements ← word
  let path ← path
  compare (.keccak ("Call indirect:" ++ Nitro.number 8 table ++ Nitro.word type)) argument.toBytes
  let shown ← orRefuse (fold "Table merkle tree:" table
    (.keccak ("Table:" ++ (.raw kind ++ Nitro.number 8 size ++ Nitro.word elements))) path)
  folded path.length
  compare shown tables.toBytes
  return (type, size, elements)

/-- An entry of a table: the hash of its type, and its value. Deployed: `computeRootFromElement` with
its `require`. Native: `indirect` up to `BAD_ELEMENTS_ROOT`. -/
def Reading.element (elements : Hash32) (index : Nat) : Reading (Hash32 × RawValue) := do
  let type ← word
  let value ← value
  let _ ← openLeaf "Table element merkle tree:" index
    (.keccak ("Table element:" ++ Nitro.word type ++ value.commitment)) elements
  return (type, value)

/-- The function that an indirect call calls. Deployed: `executeCallIndirect` up to the pushes.
Native: `indirect`. -/
def indirect (argument : Hash32) : Run Index := do
  let index ← popInteger .w32
  let (wanted, size, elements) ← read (.table argument (← module).tables)
  if size ≤ index.toNat then trap
  let (type, value) ← read (.element elements index.toNat)
  if type ≠ wanted ∨ value.type = 4 then trap
  require (value.type = 5)
  near value.content

/-- What the programs do for an operation with this argument, once the machine is set to go on with
the next instruction. Each case names the function of the deployed program, `execute...`, and
the native block. -/
def Operation.run (context : Context) (argument : Hash32) : Operation → Run Unit
  -- `Unreachable`; `trap`.
  | .unreachable => trap
  -- `Nop`; `commit`.
  | .nop => return
  -- `Return`; `return`.
  | .return => do
    let current ← frame
    modifyView fun view => { view with frames := { view.frames with top := none } }
    goToValue current.returnTo
  -- `Call`; `call`.
  | .call => do callForCaller (← get).view.pc.module (← near argument)
  -- `CallIndirect`; `indirect`.
  | .call_indirect => do
    let function ← indirect argument
    callForCaller (← get).view.pc.module function
  -- `LocalGet`; `variable`, `value`.
  | .local_get => do push (← read (.variable (← frame).locals argument.toNat)).1
  -- `LocalSet`; `variable`, `set`, `value.write`.
  | .local_set => do
    let new ← pop
    let current ← frame
    let (_, path) ← read (.variable current.locals argument.toNat)
    let locals ← orRefuse (variableRoot argument.toNat new path)
    read (.folded path.length)
    modifyView fun view =>
      { view with frames := { view.frames with top := some { current with locals } } }
  -- `GlobalGet`; `variable`, `value`.
  | .global_get => do push (← read (.variable (← module).globals argument.toNat)).1
  -- `GlobalSet`; `variable`, `set`, `value.write`.
  | .global_set => do
    let new ← pop
    let current ← module
    let (_, path) ← read (.variable current.globals argument.toNat)
    let globals ← orRefuse (variableRoot argument.toNat new path)
    read (.folded path.length)
    setModule { current with globals }
  -- `MemoryLoad`; `access`, `load`.
  | .load operation => do
    let base ← popInteger .w32
    let address := argument.toNat + base.toNat
    require (address + operation.size < 2 ^ 256)
    let current ← module
    if current.size.toNat < address + operation.size then trap
    let bytes ← read (.memory current.memory address operation.size)
    push (raw (operation.value (littleEndianValue bytes)))
  -- `MemoryStore`; `store`, `access`, `write`.
  | .store operation => do
    let value ← pop
    require (value.type.toNat = (storeType operation).number)
    let base ← popInteger .w32
    let address := argument.toNat + base.toNat
    require (address + storeSize operation < 2 ^ 256)
    let current ← module
    if current.size.toNat < address + storeSize operation then trap
    let memory ← read (.write current.memory address
      (littleEndian (storeSize operation) value.content.toNat))
    setModule { current with memory }
  -- `MemorySize`; `pages`.
  | .memory_size => do push (raw (.i32 (← module).pages))
  -- `MemoryGrow`; `grow`.
  | .memory_grow => do
    let added ← popInteger .w32
    let current ← module
    let pages := current.pages.toNat + added.toNat
    if pages ≤ current.maxPages.toNat then
      setModule { current with size := .ofNat 64 (pages * pageSize) }
      push (raw (.i32 current.pages))
    else push (raw (.i32 (-1)))
  -- `Drop`; `drop`.
  | .drop => do let _ ← pop
  -- `Select`; `select`.
  | .select => do
    let condition ← popInteger .w32
    let upper ← pop
    let lower ← pop
    push (if condition = 0 then upper else lower)
  -- `ConstPush`; `constant`. All four keep 64 bits.
  | .const type => push ⟨type.number.toUInt8, (argument.toNat % 2 ^ 64).toU256⟩
  -- `Eqz`; `eqz`. The bits above the width count.
  | .eqz width => do
    let value ← pop
    require (value.type = match width with | .w32 => 0 | .w64 => 1)
    push (raw (.i32 (if value.content = 0 then 1 else 0)))
  -- `I32RelOp`, `I64RelOp`; `compare`.
  | .compare width operation => do
    let b ← popInteger width
    let a ← popInteger width
    push (raw (.i32 (if operation.holds a b then 1 else 0)))
  -- `I32UnOp`, `I64UnOp`; `leading`, `trailing`, `popcount`.
  | .count width operation => do pushInteger width (operation.apply (← popInteger width))
  -- `I32BinOp`, `I64BinOp`; `arithmetic`.
  | .compute width operation => do
    let b ← popInteger width
    let a ← popInteger width
    match operation.apply a b with
    | some result => pushInteger width result
    | none => trap
  | .convert operation => do push (← orRefuse (converted (← pop) operation))
  -- `InitFrame`; `init.frame`. A frame that is shown goes into the hash of those below.
  | .init_frame => do
    let callerInternals ← popInteger .w32
    let callerModule ← popInteger .w32
    let returnTo ← pop
    let entered := { returnTo, locals := argument, callerModule, callerInternals }
    modifyView fun view => { view with frames := ⟨some entered, view.frames.commitment.digest⟩ }
  -- `ArbitraryJump`; `jump`.
  | .jump => do
    let instruction ← near argument
    goTo { (← get).view.pc with instruction }
  -- `ArbitraryJumpIf`; `jump.if`.
  | .jump_if => do
    let condition ← popInteger .w32
    if condition ≠ 0 then
      let instruction ← near argument
      goTo { (← get).view.pc with instruction }
  -- `MoveInternal`; `move.in`.
  | .move_to_internal => do
    let value ← pop
    modifyView fun view =>
      { view with internal := { view.internal with shown := value :: view.internal.shown } }
  -- `MoveInternal`; `move.out`.
  | .move_from_internal => do
    match (← get).view.internal.shown with
    | [] => refuse
    | top :: rest =>
      modifyView fun view => { view with internal := { view.internal with shown := rest } }
      push top
  -- `Dup`; `dup`.
  | .dup => do
    let value ← pop
    push value
    push value
  -- `CrossModuleCall`; `cross`, `call.far`.
  | .cross_module_call => do
    pushCall (← get).view.pc.module (← module).internals
    require (argument.toNat < 2 ^ 64)
    goTo ⟨.ofNat 32 (argument.toNat / 2 ^ 32), low argument, 0⟩
  -- `CrossModuleForward`; `forward`, `call.far`.
  | .cross_module_forward => do
    require (argument.toNat < 2 ^ 64)
    callForCaller (.ofNat 32 (argument.toNat / 2 ^ 32)) (low argument)
  -- `CrossModuleInternalCall`; `cross.internal`. Only 32 bits of the argument are used.
  | .cross_module_internal_call => do
    let called ← popInteger .w32
    let modules := (← get).view.modules
    let target ← read do
      let target ← .module
      let _ ← openLeaf "Module merkle tree:" called.toNat target.commitment modules
      return target
    pushCall (← get).view.pc.module (← module).internals
    goTo ⟨called, ← addIndex target.internals (low argument), 0⟩
  -- `CallerModuleInternalCall`; `caller.internal`.
  | .caller_module_internal_call => do
    pushCall (← get).view.pc.module (← module).internals
    let current ← frame
    if current.callerInternals = 0 then trap
    goTo ⟨current.callerModule, ← addIndex current.callerInternals (← near argument), 0⟩
  -- `GlobalStateAccess` with `GetOrSetBytes32`; `global.state`, `global.bytes`.
  | .get_global_state_bytes32 => do
    let state ← read (.globalState (← get).view.globalState)
    let address ← popInteger .w32
    let index ← popInteger .w32
    if 2 ≤ index.toNat then trap
    let (_, path) ← readLeaf address.toNat
    writeLeaf address.toNat
      (if index.toNat = 0 then state.blockHash else state.sendRoot).toBytes path
  -- `GlobalStateAccess` with `GetOrSetBytes32`; `global.write`.
  | .set_global_state_bytes32 => do
    let state ← read (.globalState (← get).view.globalState)
    let address ← popInteger .w32
    let index ← popInteger .w32
    if 2 ≤ index.toNat then trap
    let (content, _) ← readLeaf address.toNat
    let value := Bytes.toU256 content
    setGlobalState (if index.toNat = 0 then { state with blockHash := value }
      else { state with sendRoot := value })
  -- `GlobalStateAccess` with `GetU64`; `global.read64`.
  | .get_global_state_u64 => do
    let state ← read (.globalState (← get).view.globalState)
    let index ← popInteger .w32
    if 2 ≤ index.toNat then trap
    push (raw (.i64 (if index.toNat = 0 then state.inboxPosition else state.positionInMessage)))
  -- `GlobalStateAccess` with `SetU64`; `global.write64`.
  | .set_global_state_u64 => do
    let state ← read (.globalState (← get).view.globalState)
    let value ← popInteger .w64
    let index ← popInteger .w32
    if 2 ≤ index.toNat then trap
    setGlobalState (if index.toNat = 0 then { state with inboxPosition := value }
      else { state with positionInMessage := value })
  -- `ReadPreImage`; `input`, `input.body`. The byte after the leaf is a kind of proof.
  | .read_preimage => do
    let offset ← popInteger .w32
    let address ← popInteger .w32
    if offset.toNat % 32 ≠ 0 then trap
    let (content, path) ← readLeaf address.toNat
    let piece ← read do
      .require ((← .number 1) = 0)
      .preimage argument.toNat offset.toNat content
    deliver address.toNat content piece path
  -- `ReadInboxMessage`; `inbox`, `input.body`, `message`.
  | .read_inbox_message => do
    let offset ← popInteger .w32
    let address ← popInteger .w32
    let index ← popInteger .w64
    if argument.toNat = 0 ∧ context.setting.maxInboxMessagesRead.toNat ≤ index.toNat then trap
    let (content, path) ← readLeaf address.toNat
    read do .require ((← .number 1) = 0)
    let inbox : Inbox ← match argument.toNat with
      | 0 => pure .sequencer
      | 1 => pure .delayed
      | _ => trap
    let piece ← read (.message context.setting inbox index.toNat offset.toNat)
    deliver address.toNat content piece path
  -- `HaltAndSetFinished`; `finish`.
  | .halt_and_set_finished => throw .finish
  -- `LinkModule`; `link`, `last`, `added`.
  | .link_module => do
    let address ← popInteger .w32
    let (content, _) ← readLeaf address.toNat
    let added := Bytes.toU256 content
    let root := (← get).view.modules
    let (last, path, next) ← read (.last root)
    let modules ← match next with
      | none => do
        read (.folded path.length)
        pure (growTree root path.length added 0)
      | some path => do
        let root ← orRefuse (fold "Module merkle tree:" (last + 1) (word added) path)
        read (.folded path.length)
        pure root.digest
    modifyView fun view => { view with modules }
    push (if last + 1 = 2 ^ 32 then ⟨0, context.full⟩ else raw (.i32 (.ofNat 32 (last + 1))))
  -- `UnlinkModule`; `last`, `remove.module`, `shrink`.
  | .unlink_module => do
    let (last, path, _) ← read (.last (← get).view.modules)
    let modules ←
      if powerOfTwo last then orRefuse path.getLast?
      else do
        let root ← orRefuse (fold "Module merkle tree:" last zeroHash path)
        read (.folded path.length)
        pure root.digest
    modifyView fun view => { view with modules }
  -- `NewCoThread`; `new`.
  | .new_cothread => do
    if (← get).view.recovery ≠ absent then trap
    modifyView fun view => { view with
      otherValues := view.otherValues.pushNew, otherFrames := view.otherFrames.pushNew }
  -- `PopCoThread`; `remove`.
  | .pop_cothread => do
    let view := (← get).view
    if view.recovery ≠ absent ∨ view.otherFrames.inactive = absent then trap
    let otherValues ← read (.popOther view.otherValues)
    let otherFrames ← read (.popOther view.otherFrames)
    modifyView fun view => { view with otherValues, otherFrames }
  -- `SwitchCoThread`; `switch`, `switch.main`, `switch.enter`. Only 32 bits of the offset are used.
  | .switch_thread => do
    let view := (← get).view
    if view.otherFrames.inactive = absent then trap
    if argument = 0 then
      if view.recovery = absent then trap
      modifyView fun view => { view with recovery := absent }
    else
      if view.recovery ≠ absent then trap
      let after ← addIndex view.pc.instruction (low argument)
      require (after ≠ 0)
      modifyView fun view =>
        { view with recovery := { view.pc with instruction := after - 1 }.number.toU256 }
    match (← get).view.switch with
    | some view => modifyView fun _ => view
    | none => trap
where
  /-- Put another global state in place. Native: `global.commit`. -/
  setGlobalState (state : GlobalState) : Run Unit :=
    modifyView fun view => { view with globalState := state.commitment.digest }

end Blanc.Nitro.Check
