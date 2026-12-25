import Blanc.Nitro.Check.Execute

/-!
# The check of a proof
-/

namespace Blanc.Nitro.Check

open Jaune

/-- What an accepted proof gives. -/
structure Checked where
  /-- The hash that the program returns. -/
  after : Hash32
  /-- The strings whose Keccak-256 digest was compared, and those that this digest is made from. -/
  opened : List Bytes
  /-- The strings whose SHA-256 digest was compared. -/
  sha256 : List Bytes
  /-- The inputs that the point evaluation precompile accepted. -/
  points : List Bytes
  /-- The accumulators that the Bridge was asked for. -/
  questions : List (Inbox × BitVec 64)
  /-- How many bytes of the proof were read, besides the content of a preimage or a message. -/
  taken : Nat
  /-- How many layers of Merkle paths were hashed. A path that is used twice counts twice. -/
  folds : Nat
  /-- How many values the two windows of the machine show. -/
  values : Nat

/-- The machine that starts a program. Deployed: `getStartMachineHash`. Native: `restart`. -/
def startView (globalState modules : Hash32) : View where
  values := ⟨[raw (.i32 0), raw (.i32 0), raw .refNull], 0⟩
  otherValues := ⟨absent, 0⟩
  internal := ⟨[], 0⟩
  frames := ⟨none, 0⟩
  otherFrames := ⟨absent, 0⟩
  globalState := globalState
  pc := ⟨0, 0, 0⟩
  recovery := absent
  modules := modules

/-- The hash after an instruction has failed. Deployed: the capture of errors in `proveOneStep`.
Native: `trap`. If the main thread has no stack, or the place to go on is none, the programs keep
what they have. -/
def View.afterFailure (view : View) : Option Commitment :=
  if view.recovery = absent then some (stopped "Machine errored:" view.globalState)
  else
    let switched := (view.switch).getD view
    if view.recovery.toNat < 2 ^ 96 then
      { switched with pc := place view.recovery.toNat, recovery := absent }.commitment
    else switched.commitment

namespace Reading

/-- The instruction that a module comes to next. Deployed: the second half of the block in
`proveOneStep`. Native: `module`. -/
def instruction (pc : ProgramCounter) (functions : Hash32) : Reading RawInstruction := do
  let chunk ← instructions
  let codePath ← path
  let functionPath ← path
  let code ← orRefuse (fold "Instruction merkle tree:" (pc.instruction.toNat / chunkSize)
    (chunkCommitment chunk) codePath)
  let shown ← orRefuse (fold "Function merkle tree:" pc.function.toNat
    (.keccak ("Function:" ++ code)) functionPath)
  folded (codePath.length + functionPath.length)
  compare shown functions.toBytes
  orRefuse chunk[pc.instruction.toNat % chunkSize]?

/-- Carry out an instruction. Deployed: `executeOneStep` of a prover, and the rest of
`proveOneStep`. Native: `execute` and all after it. -/
def execute (context : Context) (instruction : RawInstruction) (view : View) (module : ModuleView)
    (modulePath : List Hash32) : Reading Hash32 := fun proof => do
  let operation ← operation instruction.opcode
  let (result, shown) ← (operation.run context instruction.argument).run.run
    { view, module, modulePath, proof }
  let after ← match result with
    | .ok _ => shown.view.commitment
    | .error .finish => some (stopped "Machine finished:" shown.view.globalState)
    | .error .failure => shown.view.afterFailure
  return (after.digest, shown.proof)

/-- The hash after a running machine has made a step. Deployed: `proveOneStep` from the test of
`MAX_STEPS` on. Native: `before.check`, `module`. -/
def running (context : Context) (step : Nat) (view : View) : Reading Hash32 := do
  if step = lastStep then return (stopped "Machine errored:" view.globalState).digest
  require (step + 1 < 2 ^ 256)
  let module ← module
  let modulePath ← openLeaf "Module merkle tree:" view.pc.module.toNat module.commitment view.modules
  let instruction ← instruction view.pc module.functions
  require (view.pc.instruction.toNat + 1 < 2 ^ 32)
  let pc := { view.pc with instruction := view.pc.instruction + 1 }
  execute context instruction { view with pc } module modulePath

/-- The hash after a machine that has stopped. Deployed: the branch for a halted machine in
`proveOneStep`. Native: `halt.end`. -/
def halted (context : Context) (step : Nat) (finished : Bool) (globalState : Hash32) :
    Reading Hash32 := do
  let state ← Reading.globalState globalState
  if finished ∧ step = 0 ∧ state.inboxPosition.toNat < context.setting.maxInboxMessagesRead.toNat then
    return (← orRefuse (startView globalState context.start).commitment).digest
  return (stoppedHash finished globalState).digest
where
  /-- The commitment to the machine. -/
  stoppedHash (finished : Bool) (globalState : Hash32) : Commitment :=
    stopped (if finished then "Machine finished:" else "Machine errored:") globalState

/-- The whole check. Deployed: `proveOneStep`. Native: `prove`. -/
def step (context : Context) (step : Nat) (before : Hash32) : Reading Hash32 := do
  let status ← number 1
  let view ← view
  match status with
  | 0 =>
    compare (← orRefuse view.commitment) before.toBytes
    running context step view
  | 1 =>
    compare (stopped "Machine finished:" view.globalState) before.toBytes
    halted context step true view.globalState
  | 2 =>
    compare (stopped "Machine errored:" view.globalState) before.toBytes
    halted context step false view.globalState
  | _ => refuse

end Reading

/-- What both programs do with the bytes of a proof, for the step with this number and this hash of
the machine before it. -/
def check (context : Context) (step : Nat) (before : Hash32) (proof : Bytes) : Option Checked := do
  let (after, read) ← (Reading.step context step before).run { rest := proof }
  return { after, opened := read.opened, sha256 := read.sha256, points := read.points,
           questions := read.questions, taken := read.taken, folds := read.folds, values := read.values }

end Blanc.Nitro.Check
