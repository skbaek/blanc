import Blanc.Chain.PointEvaluationResult
import Blanc.Nitro.Check.Cothreads
import Blanc.Nitro.Osp.Verifier

/-!
# What the theorems about the two verifiers speak of

The calls to a verifier, the answers of the Bridge, what is relied on cryptography for, what an
honest party has to have, and the gas. `Blanc.Nitro.Osp.Headline` has the theorems.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Chain.CallView

/--
The bytes by which the verifiers know a machine.
-/
def Machine.hash (machine : Machine) : Bytes := machine.commitment.bytes

/-! ## What the verifier is asked -/

/--
The input of a call that asks for one step: the function's selector, seven words and the proof.
-/
def proveOneStepInput (setting : Setting) (bridge : Address) (step : Nat) (before : Machine)
    (proof : Bytes) : Bytes :=
  callData "proveOneStep((uint256,address,bytes32),uint256,bytes32,bytes)" <|
    -- The number of batches that may be read, the Bridge, and the root of the program's modules.
    setting.maxInboxMessagesRead.toBytes ++ wordOf bridge.toNat ++
      (modulesRoot setting.program).bytes ++
    -- The number of the step, and the machine before it.
    wordOf step ++ before.hash ++
    -- The place of the proof, counted in bytes from the first of the seven words, and the proof.
    wordOf 192 ++ abiBytes proof

/-! ## What the Bridge answers -/

/--
The function of the Bridge that gives its accumulator for a message.
-/
def Inbox.getter : Inbox → String
  | .sequencer => "sequencerInboxAccs(uint256)"
  | .delayed => "delayedInboxAccs(uint256)"

/--
A contract, `asker`, asks the Bridge for its accumulator for message number `index` of an inbox.
-/
structure AsksAccumulator (asker bridge : Address) (inbox : Inbox) (index : BitVec 64)
    (made : Call) : Prop where
  /-- This runs the Bridge's code on the Bridge's storage. -/
  target : made.message.codeAddress = some bridge ∧ made.message.context.recipient = bridge
  /-- It is this contract that asks. -/
  caller : made.message.context.caller = asker
  /-- It sends no value. -/
  value : made.message.context.value = 0
  /-- This is what it asks. -/
  input : made.message.context.calldata = callData inbox.getter (wordOf index.toNat)

/--
Whenever the Bridge gives the verifier an accumulator in this call, it is that of the setting.
-/
def BridgeIsTruthful (verifier : Verifier) (setting : Setting) (bridge : Address)
    (call : Jaune.Frame) : Prop :=
  -- What is called at its address is its own code.
  DoesNotDelegate call.checkpoint.world bridge ∧
    -- Any call that is made, with what is done inside it and the state after it.
    ∀ made inside after, .call made inside after ∈ activity call →
      ∀ inbox index,
        AsksAccumulator (verifier.asker call.message.context.recipient) bridge inbox index made →
        ∀ output, replyBytes? made.result = some output →
          output = (setting.accumulator inbox index.toNat).toBytes

/--
The accumulators that a verifier asks the Bridge for if the step reads this message: that of the
message and that of the one before it, and for a batch also that of the last of the delayed messages
that the batch counts.
-/
def Supply.AsksAbout (supply : Supply) (inbox : Inbox) (index : Nat) : Prop :=
  match supply with
  | .message read number content =>
    -- The message itself, or the one before it.
    (inbox = read ∧ (index = number.toNat ∨ index + 1 = number.toNat)) ∨
      -- The last delayed message that comes before the batch.
      (read = .sequencer ∧ inbox = .delayed ∧ index + 1 = delayedCount content)
  -- No other step asks the Bridge.
  | _ => False

/--
Whenever the verifier asks the Bridge in this call for an accumulator that the step needs, with
15,000 gas or more and with room for one more call inside, the Bridge gives that of the setting and
uses no more gas than that. A step that asks no question needs no reply.
-/
def BridgeAnswers (verifier : Verifier) (setting : Setting) (bridge : Address) (supply : Supply)
    (call : Jaune.Frame) : Prop :=
  -- What is called at its address is its own code.
  DoesNotDelegate call.checkpoint.world bridge ∧
    -- Any call that is made, with what is done inside it and the state after it.
    ∀ made inside after, .call made inside after ∈ activity call →
      ∀ inbox index, supply.AsksAbout inbox index.toNat →
        AsksAccumulator (verifier.asker call.message.context.recipient) bridge inbox index made →
          -- The Bridge is a proxy, which calls its implementation.
          15000 ≤ made.message.gas ∧ 1 ≤ made.message.context.depthLeft →
            ReturnsWithin 15000 made.message made.result
              (setting.accumulator inbox index.toNat).toBytes

/-! ## What the verifiers rely on cryptography for -/

/--
A stronger certificate for the closed example. All its Keccak-256 inputs have distinct hashes
for distinct strings and avoid both reserved words.
-/
structure NoKeccakCollision (strings : List Bytes) : Prop where
  /-- Different strings have different hashes. -/
  distinct : ∀ first ∈ strings, ∀ second ∈ strings,
    Bytes.keccak first = Bytes.keccak second → first = second
  /-- No string has a hash that Nitro uses to mark an empty stack or an unused leaf, or that there
  is no cothread: 32 zero bytes, or 32 bytes with every bit set. -/
  unreserved : ∀ string ∈ strings,
    (Bytes.keccak string).toBytes ∉ [List.replicate 32 0, List.replicate 32 0xff]

/-- A string used to commit to this machine that also occurs in a function type commitment. -/
def Machine.HashesTypeString (machine : Machine) (string : Bytes) : Prop :=
  string ∈ machine.commitment.hashed ∧ Check.TypeString string

/--
For an honest witness, the hashes used to compare function types distinguish those types.
The stacks that must be shown also have hashes distinct from the marker for a missing thread.
-/
structure HonestHashes (step : Nat) (machine after : Machine) : Prop where
  /-- Compare the strings used in function type commitments before the step. -/
  types : Check.NoCollision machine.HashesTypeString
  /-- The running thread and the main thread are present before the step. -/
  before : Check.StacksPresent machine
  /-- A cothread instruction may inspect the waiting threads. -/
  waiting : Check.WaitingPresent True step machine
  /-- The running thread and the main thread are present after the step. -/
  result : Check.StacksPresent after

/--
The strings hashed by this call or when committing to the machine before the step.
-/
noncomputable def openingStrings (machine : Machine) (call : Jaune.Frame) : List Bytes :=
  (activity call).filterMap hashInput? ++ machine.commitment.hashed

/--
Every byte string that is hashed with Keccak-256 in this call, or in working out the commitments of
the machine and of the supply.
-/
noncomputable def hashedStrings (setting : Setting) (machine : Machine) (supply : Supply)
    (call : Jaune.Frame) : List Bytes :=
  openingStrings machine call ++ (supply.commitment setting).hashed

/--
The point at which the polynomial of a blob has the word number `index` as its value.
-/
def blobPoint (index : Nat) : Nat :=
  -- The order of the scalar field of BLS12-381.
  let order := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
  -- The points are the powers of a root of unity, taken in the order of their exponents with the
  -- 12 bits of each reversed (EIP-4844).
  7 ^ ((order - 1) / 4096 * (BitVec.ofNat 12 index).reverse.toNat) % order

/--
The hash comparisons and blob checks in this call are reliable. Stack and tree hashes used for
openings avoid the markers that stand for empty or missing entries.
-/
structure CryptographyHolds (setting : Setting) (step : Nat) (machine : Machine)
    (supply : Supply) (call : Jaune.Frame) : Prop where
  /-- Keccak-256 has no collision here. -/
  keccak : Check.NoCollision (Membership.mem (hashedStrings setting machine supply call))
  /-- A tagged stack or tree input in the call or the machine commitment never hashes to zero. -/
  nonzero : Check.NoZero (Membership.mem (openingStrings machine call))
  /-- A waiting stack that this instruction tests is distinguishable from a missing stack. -/
  waiting : Check.WaitingPresent False step machine
  /-- No other string than the preimage has its SHA-256 hash, among those that are hashed here. -/
  sha256 : ∀ content, supply = .preimage content →
    ∀ input, (∃ item ∈ activity call, Accepts 0x02 input item) →
      Bytes.sha256 input = Bytes.sha256 content → input = content
  /-- What the point evaluation precompile accepts here is true of the blob that it is about, the
  one that the setting has for the hash. The input starts with the versioned hash of the blob, a
  point, and the value there. -/
  kzg : ∀ input, (∃ item ∈ activity call, Accepts 0x0A input item) →
    ∀ index < 4096, input.extract 32 64 = wordOf (blobPoint index) →
      input.extract 64 96 = (setting.blob (Bytes.toU256 (input.take 32))).extract
        (32 * index) (32 * index + 32)

/-! ## What is left open about a delayed message -/

/--
A supply with these 12 bytes in front of the sender's address, if it is a delayed message.
-/
def Supply.withSenderPadding (padding : Vector UInt8 12) : Supply → Supply
  -- They are bytes 1 to 12.
  | .message .delayed index content =>
    .message .delayed index (content.take 1 ++ padding.toList ++ content.drop 13)
  -- Any other supply is as it was.
  | supply => supply

/-! ## What an honest party has to have -/

/--
What the step reads if it reads a preimage: the kind of the hash, the hash, and the offset in the
preimage.
-/
def Machine.preimageRead? (step : Nat) : Machine → Option (PreimageKind × Bytes × Nat)
  | .running state => do
    -- At the last step the program fails whatever its instruction is.
    guard (step ≠ lastStep)
    -- Another instruction reads no preimage.
    let .read_preimage kind ← state.instruction | none
    -- The module that is running.
    let module ← state.modules[state.pc.module.toNat]?
    -- The instruction fails, and reads no preimage, unless the offset is that of a word and there
    -- is a whole word of memory at the address, which lies below the offset on the stack.
    let offset := integerAt state.active.values 0
    guard (offset % 32 = 0)
    -- This word is the hash.
    let hash ← module.memory.readWord (integerAt state.active.values 1)
    return (kind, hash, offset)
  -- A machine that has stopped reads nothing.
  | .finished _ | .errored _ => none

/--
The verifiers accept a proof of the preimage that the step reads, if it reads one.
-/
def Machine.PreimageIsProvable (step : Nat) (supply : Supply) (blobProof : Bytes)
    (machine : Machine) : Prop :=
  ∀ kind hash offset content, machine.preimageRead? step = some (kind, hash, offset) →
    supply = .preimage content →
      match kind with
      -- The read starts no later than where the preimage ends. The rule allows it to start after
      -- the end, and gives no bytes then, but the verifiers revert.
      | .keccak256 | .sha256 => offset ≤ content.length
      -- The verifiers ask the point evaluation precompile about a blob, wherever the read starts.
      | .versionedHash =>
        -- The proof is about the blob with this hash, and the precompile accepts it.
        (blobProof.take 32 = hash ∧ PointEvaluationAccepted blobProof) ∧
          -- It is about the word that is read. For a read past the end it may be about any word.
          (offset < content.length → blobProof.extract 32 96 =
            wordOf (blobPoint (offset / 32)) ++ content.extract offset (offset + 32))

/--
The gas that is enough for one step with a proof of this many bytes.
-/
def Verifier.stepGas (proofSize : Nat) (verifier : Verifier) : Nat :=
  -- What the dearest step needs if the proof is short.
  let short := match verifier with
    | .deployed => 3500000
    | .native => 150000
  -- Every byte is read and copied. The price of memory grows with the square of its size.
  short + proofSize + proofSize ^ 2 / 200000

/-! ## The two functions that only hash -/

/--
A machine that has stopped, as `getMachineHash` is asked about it: the global state in four words
and the status in one.
-/
def getMachineHashInput (status : Nat) (globalState : GlobalState) : Bytes :=
  callData "getMachineHash(((bytes32[2],uint64[2]),uint8))" <|
    globalState.blockHash.toBytes ++ globalState.sendRoot.toBytes ++
      wordOf globalState.inboxPosition.toNat ++ wordOf globalState.positionInMessage.toNat ++
      wordOf status

/--
The input of `getStartMachineHash`: the commitment to a global state, and the root of the modules.
-/
def getStartMachineHashInput (setting : Setting) (globalState : GlobalState) : Bytes :=
  callData "getStartMachineHash(bytes32,bytes32)"
    (globalState.commitment.bytes ++ (modulesRoot setting.program).bytes)

end Blanc.Nitro
