import Blanc.Chain.PointEvaluationResult
import Blanc.Nitro.Osp.Verifier

/-!
# The two one-step verifiers are right

An Arbitrum dispute narrows a disagreement down to one step of a WAVM machine. A verifier on
Ethereum then takes that step itself, from proof bytes that show the machine. The theorems here say
that no proof bytes make it give a wrong result, and that an honest party can always make it give
the right one. They hold for the contracts that Arbitrum One uses and for the native verifier.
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
    abiWord setting.maxInboxMessages.toNat ++ abiWord bridge.toNat ++
      (modulesRoot setting.program).bytes ++
    -- The number of the step, and the machine before it.
    abiWord step ++ before.hash ++
    -- The place of the proof, counted in bytes from the first of the seven words, and the proof.
    abiWord 192 ++ abiBytes proof

/-! ## What the Bridge answers -/

/--
The function of the Bridge that gives its record of a message.
-/
def Inbox.getter : Inbox → String
  | .sequencer => "sequencerInboxAccs(uint256)"
  | .delayed => "delayedInboxAccs(uint256)"

/--
A call asks the Bridge for its record of message number `index` of an inbox.
-/
def AsksRecord (bridge : Address) (inbox : Inbox) (index : BitVec 64) (made : Call) : Prop :=
  -- It runs the Bridge's code on the Bridge's storage.
  (made.message.codeAddress = some bridge ∧ made.message.context.recipient = bridge) ∧
    made.message.context.calldata = callData inbox.getter (abiWord index.toNat)

/--
Whenever the Bridge gives a record in this call, it is the record of the setting.
-/
def BridgeIsTruthful (setting : Setting) (bridge : Address) (call : Jaune.Frame) : Prop :=
  -- Any call that is made, with what is done inside it and the state after it.
  ∀ made inside after, .call made inside after ∈ activity call →
    ∀ inbox index, AsksRecord bridge inbox index made →
      ∀ output, replyBytes? made.result = some output →
        output = (setting.record inbox index.toNat).toBytes

/--
Whenever the Bridge is asked for a record in this call, with 15,000 gas or more and with room for
one more call inside, it gives the record of the setting and uses no more gas than that. So every
message that the step has to do with is there.
-/
def BridgeAnswers (setting : Setting) (bridge : Address) (call : Jaune.Frame) : Prop :=
  -- Any call that is made, with what is done inside it and the state after it.
  ∀ made inside after, .call made inside after ∈ activity call →
    ∀ inbox index, AsksRecord bridge inbox index made →
      -- The Bridge is a proxy, which calls its implementation.
      15000 ≤ made.message.gas ∧ 1 ≤ made.message.context.depthLeft →
        ReturnsWithin 15000 made.message made.result (setting.record inbox index.toNat).toBytes

/-! ## Coincidences of hashes -/

/--
Every byte string that is hashed with Keccak-256 in this call, or in working out the commitments of
the machine and of the supply.
-/
noncomputable def hashedStrings (setting : Setting) (machine : Machine) (supply : Supply)
    (call : Jaune.Frame) : List Bytes :=
  (activity call).filterMap hashInput? ++ machine.commitment.hashed ++
    (supply.commitment setting).hashed

/--
No hash is one of the two values that mark an empty stack: 32 zero bytes, and 32 bytes with every
bit set.
-/
def NoReservedHash (strings : List Bytes) : Prop :=
  ∀ string ∈ strings, (Bytes.keccak string).toBytes ∉ [List.replicate 32 0, List.replicate 32 0xff]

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
No coincidence of hashes helps whoever makes up the proof in this call.
-/
structure NoCoincidence (setting : Setting) (machine : Machine) (supply : Supply) (call : Jaune.Frame) :
    Prop where
  /-- Different strings have different Keccak-256 hashes. -/
  keccak : ∀ first ∈ hashedStrings setting machine supply call,
    ∀ second ∈ hashedStrings setting machine supply call,
      Bytes.keccak first = Bytes.keccak second → first = second
  /-- No string has the hash that marks an empty stack. -/
  reserved : NoReservedHash (hashedStrings setting machine supply call)
  /-- No other string than the preimage is found to have its SHA-256 hash. -/
  sha256 : ∀ content, supply = .preimage content →
    ∀ input, (∃ item ∈ activity call, Accepts 0x02 input item) →
      Bytes.sha256 input = Bytes.sha256 content → input = content
  /-- What the precompile accepts about a blob is true of the blob. -/
  blob : ∀ content, supply = .preimage content →
    ∀ input, (∃ item ∈ activity call, Accepts 0x0A input item) →
      ∀ index < 4096, input.extract 32 64 = abiWord (blobPoint index) →
        input.extract 64 96 = content.extract (32 * index) (32 * index + 32)

/-! ## No wrong result -/

/--
A supply with these 12 bytes in front of the sender's address, if it is a delayed message.
-/
def Supply.withSenderPadding (padding : Vector UInt8 12) : Supply → Supply
  -- They are bytes 1 to 12.
  | .message .delayed index content =>
    .message .delayed index (content.take 1 ++ padding.toList ++ content.drop 13)
  -- Any other supply is as it was.
  | supply => supply

/--
No proof bytes make a verifier return anything but the commitment of the machine after the step.

The Bridge's record of a delayed message does not cover the 12 bytes in front of the sender's
address. They are zero in every message that Nitro makes, but no verifier checks it. So a step
that reads them may be proved with any 12 bytes there, and only this is left open.

## What it does not say

* That the call returns at all: a call with a wrong proof reverts. `proveOneStep_complete` is about
  the right proof.
* What happens where the rule gives no next machine. This is so for a program that Nitro does not
  make from valid WebAssembly, for a supply that is not what the step reads, and after the last step
  of a dispute.
-/
theorem proveOneStep_sound
    -- The verifier, and the call to it.
    {verifier : Verifier} {call : Jaune.Frame}
    -- What the dispute is about: the program and the inboxes, the Bridge that is asked for the
    -- records of messages, the number of the step, and the machine before it.
    {setting : Setting} {bridge : Address} {step : Nat} {machine : Machine}
    -- What the step needs from outside.
    {supply : Supply}
    -- The proof bytes, which may be any, and what the verifier returns.
    {proof output : Bytes}
    -- The verifier is asked to take this step.
    (asked : verifier.Asked call (proveOneStepInput setting bridge step machine proof))
    -- With this supply the rule gives a next machine.
    (defined : (machine.next setting step supply).isSome)
    -- The machine is one that a program can come to.
    (wellFormed : machine.WellFormed)
    -- The Bridge tells the truth.
    (bridgeIsTruthful : BridgeIsTruthful setting bridge call)
    -- No one has found a coincidence of hashes to use here.
    (noCoincidence : NoCoincidence setting machine supply call)
    -- The verifier has returned `output`.
    (returned : replyBytes? (outcome call) = some output) :
    -- It is the commitment of the machine that the rule gives, with some 12 bytes in front of the
    -- sender's address if the supply is a delayed message.
    ∃ padding,
      (machine.next setting step (supply.withSenderPadding padding)).map Machine.hash =
        some output := by
  sorry

/-! ## The right result for the right proof -/

/--
What the next instruction reads if it reads a preimage: the kind of the hash, the hash, and the
offset in the preimage.
-/
def Running.preimageRead? (state : Running) : Option (PreimageKind × Bytes × Nat) := do
  let .read_preimage kind ← state.instruction | none
  let module ← state.modules[state.pc.module.toNat]?
  -- The instruction fails, and reads no preimage, unless the offset is that of a word and there is
  -- a whole word of memory at the address, which lies below the offset on the stack.
  let offset := integerAt state.active.values 0
  guard (offset % 32 = 0)
  -- This word is the hash.
  let hash ← module.memory.readWord (integerAt state.active.values 1)
  return (kind, hash, offset)

/--
The verifiers can check the preimage that is read, if one is.
-/
def Running.CanShowPreimage (state : Running) (supply : Supply) (blobProof : Bytes) : Prop :=
  ∀ kind hash offset content, state.preimageRead? = some (kind, hash, offset) →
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
            abiWord (blobPoint (offset / 32)) ++ content.extract offset (offset + 32))

/--
The verifiers can check the proof bytes that `Machine.witness` gives for a machine.
-/
def Machine.CanShow (step : Nat) (supply : Supply) (blobProof : Bytes) : Machine → Prop
  -- At the last step the program fails whatever its instruction is, so no preimage is shown.
  | .running state => step ≠ lastStep → state.CanShowPreimage supply blobProof
  -- A machine that has stopped shows no preimage.
  | .finished _ | .errored _ => True

/--
The gas that is enough for one step with a proof of this many bytes.
-/
def Verifier.stepGas (proofSize : Nat) (verifier : Verifier) : Nat :=
  -- What the dearest step needs if the proof is short.
  let short := match verifier with
    | .deployed => 3500000
    | .native => 120000
  -- Every byte is read and copied. The price of memory grows with the square of its size.
  short + proofSize + proofSize ^ 2 / 200000

/--
An honest party can always make a verifier return the commitment of the machine after the step. The
call to send is spelled out: its input is `proveOneStepInput` with the proof `Machine.witness`.

## What it does not say

* What the party has to know. It needs the whole machine before the step, the preimage, message or
  module that the step reads, and a KZG proof for a word of a blob.
* That a transaction can carry the proof. `Machine.witness_length_le` bounds its size.
-/
theorem proveOneStep_complete
    -- The verifier, and the call to it.
    {verifier : Verifier} {call : Jaune.Frame}
    -- What the dispute is about: the program and the inboxes, the Bridge that is asked for the
    -- records of messages, the number of the step, and the machine before it.
    {setting : Setting} {bridge : Address} {step : Nat} {machine : Machine}
    -- What the step needs from outside, and the machine that the rule then gives.
    {supply : Supply} {after : Machine}
    -- What the point evaluation precompile checks if the step reads a blob.
    {blobProof : Bytes}
    -- The verifier is asked to take this step, with the proof bytes of an honest party.
    (asked : verifier.Asked call (proveOneStepInput setting bridge step machine
      (machine.witness step supply blobProof).bytes))
    -- The rule gives this next machine.
    (rule : machine.next setting step supply = some after)
    -- The machine is one that a program can come to, and its proof can be checked.
    (showable : machine.WellFormed ∧ machine.CanShow step supply blobProof)
    -- The Bridge gives its records.
    (bridgeAnswers : BridgeAnswers setting bridge call)
    -- No hash that commits to one of the two machines is a reserved value.
    (noReservedHash : NoReservedHash (machine.commitment.hashed ++ after.commitment.hashed))
    -- The call has enough gas, though no more than 64 bits can count, and room for the calls inside
    -- it: to a prover, to the Bridge, and to the implementation of the Bridge.
    (resources : verifier.stepGas (machine.witness step supply blobProof).bytes.length ≤
      call.message.gas ∧ call.message.gas < 2 ^ 64 ∧ 3 ≤ call.message.context.depthLeft) :
    -- The verifier returns the commitment of this machine, and uses no more gas than that.
    ReturnsWithin (verifier.stepGas (machine.witness step supply blobProof).bytes.length)
      call.message (outcome call) after.hash := by
  sorry

/-! ## The commitments that a dispute starts from -/

/--
A machine that has stopped, as `getMachineHash` is asked about it: the global state in four words
and the status in one.
-/
def getMachineHashInput (status : Nat) (globalState : GlobalState) : Bytes :=
  callData "getMachineHash(((bytes32[2],uint64[2]),uint8))" <|
    globalState.blockHash.toBytes ++ globalState.sendRoot.toBytes ++
      abiWord globalState.inboxPosition.toNat ++ abiWord globalState.positionInMessage.toNat ++
      abiWord status

/--
Whatever a verifier returns for the commitment of a machine that has finished or failed is the
commitment of this machine, and 10,000 gas is enough to get it.

A dispute between two assertions starts from two such commitments, which the challenge manager asks
the verifier for.
-/
theorem getMachineHash_correct
    -- The verifier, and the call to it.
    {verifier : Verifier} {call : Jaune.Frame}
    -- The machine: its global state, and whether it has failed.
    {globalState : GlobalState} {failed : Bool}
    -- The verifier is asked about it. The status is 1 if it has finished and 2 if it has failed.
    (asked : verifier.Asked call (getMachineHashInput (if failed then 2 else 1) globalState)) :
    -- This is its commitment.
    let hash := (if failed then Machine.errored globalState else .finished globalState).hash
    -- Nothing else is ever returned.
    (∀ output, replyBytes? (outcome call) = some output → output = hash) ∧
      -- It is returned if there is enough gas.
      (10000 ≤ call.message.gas → ReturnsWithin 10000 call.message (outcome call) hash) := by
  sorry

end Blanc.Nitro
