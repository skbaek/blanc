import Blanc.Chain.PointEvaluationResult
import Blanc.Nitro.Osp.Verifier

/-!
# The two one-step verifiers are right

An Arbitrum dispute narrows a disagreement down to one step of a WAVM machine. A verifier on
Ethereum then takes that step itself, from proof bytes that show the machine. The theorems here say
that no proof bytes make it give a wrong result, and that an honest party can always make it give
the right one. They hold for the contracts that Arbitrum One uses and for the native verifier.

The reader has a stake in a dispute: they take part in it, or hold assets on the chain that it is
about. The comment on each premise says how they settle it: it is **chosen** by whoever sends the
call, **read** from the chain, **worked out** from the machine, **proved** by a theorem that is
named, or **virtually certain**.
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
The verifier asks the Bridge for its accumulator for message number `index` of an inbox.
-/
structure AsksAccumulator (verifier : Verifier) (call : Jaune.Frame) (bridge : Address)
    (inbox : Inbox) (index : BitVec 64) (made : Call) : Prop where
  /-- This runs the Bridge's code on the Bridge's storage. -/
  target : made.message.codeAddress = some bridge ∧ made.message.context.recipient = bridge
  /-- It is the verifier that asks. -/
  caller : made.message.context.caller = verifier.reader call.message.context.recipient
  /-- It sends no value. -/
  value : made.message.context.value = 0
  /-- This is what it asks. -/
  input : made.message.context.calldata = callData inbox.getter (wordOf index.toNat)

/--
A call to the Bridge runs the Bridge's own code, and not that of another account (EIP-7702).
-/
def BridgeRunsItsCode (bridge : Address) (call : Jaune.Frame) : Prop :=
  ¬ isValidDelegation (codeAt call.checkpoint.world bridge)

/--
The Bridge runs its own code, and whenever it gives the verifier an accumulator in this call, it is
that of the setting.
-/
def BridgeIsTruthful (verifier : Verifier) (setting : Setting) (bridge : Address)
    (call : Jaune.Frame) : Prop :=
  -- What is called at its address is its own code.
  BridgeRunsItsCode bridge call ∧
    -- Any call that is made, with what is done inside it and the state after it.
    ∀ made inside after, .call made inside after ∈ activity call →
      ∀ inbox index, AsksAccumulator verifier call bridge inbox index made →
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
The Bridge runs its own code. Whenever the verifier asks it in this call for an accumulator that
`about` holds of, with 15,000 gas or more and with room for one more call inside, it gives that of
the setting and uses no more gas than that. So it has the message.
-/
def BridgeAnswers (verifier : Verifier) (setting : Setting) (bridge : Address)
    (about : Inbox → Nat → Prop) (call : Jaune.Frame) : Prop :=
  -- What is called at its address is its own code.
  BridgeRunsItsCode bridge call ∧
    -- Any call that is made, with what is done inside it and the state after it.
    ∀ made inside after, .call made inside after ∈ activity call →
      ∀ inbox index, about inbox index.toNat →
        AsksAccumulator verifier call bridge inbox index made →
          -- The Bridge is a proxy, which calls its implementation.
          15000 ≤ made.message.gas ∧ 1 ≤ made.message.context.depthLeft →
            ReturnsWithin 15000 made.message made.result
              (setting.accumulator inbox index.toNat).toBytes

/-! ## What the verifiers rely on cryptography for -/

/--
Among these byte strings there is no collision of Keccak-256.
-/
structure NoKeccakCollision (strings : List Bytes) : Prop where
  /-- Different strings have different hashes. -/
  distinct : ∀ first ∈ strings, ∀ second ∈ strings,
    Bytes.keccak first = Bytes.keccak second → first = second
  /-- No string has a hash that Nitro uses to mark an empty stack or an unused leaf, or that there
  is no cothread: 32 zero bytes, or 32 bytes with every bit set. -/
  unreserved : ∀ string ∈ strings,
    (Bytes.keccak string).toBytes ∉ [List.replicate 32 0, List.replicate 32 0xff]

/--
Every byte string that is hashed with Keccak-256 in this call, or in working out the commitments of
the machine and of the supply.
-/
noncomputable def hashedStrings (setting : Setting) (machine : Machine) (supply : Supply)
    (call : Jaune.Frame) : List Bytes :=
  (activity call).filterMap hashInput? ++ machine.commitment.hashed ++
    (supply.commitment setting).hashed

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
Whoever made up the proof in this call has broken neither of the hash functions, nor the KZG
commitments of blobs.
-/
structure CryptographyHolds (setting : Setting) (machine : Machine) (supply : Supply)
    (call : Jaune.Frame) : Prop where
  /-- Keccak-256 has no collision here. -/
  keccak : NoKeccakCollision (hashedStrings setting machine supply call)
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

The challenge manager confirms an edge that spans one step if its verifier returns the commitment
that the edge ends with. So it confirms no wrong one (`confirmed_edge_is_right`).

The Bridge's accumulator for a delayed message does not cover the 12 bytes in front of the sender's
address. They are zero in every message that Nitro makes, but no verifier checks it. So a step
that reads them may be proved with any 12 bytes there, and only this is left open.

## What it does not say

* That the call returns at all: a call with a wrong proof reverts. `proveOneStep_complete` is about
  the right proof.
* What happens where the rule gives no next machine. This is so for a program that Nitro does not
  make from valid WebAssembly, for a supply that is not what the step reads, and after the last step
  of a dispute. `Blanc.Nitro.Wavm.Step` has the whole list.
* That the setting is that of the chain. The number of batches is in the input of the call, but
  whoever uses the theorem has to read the accumulators and the blobs from the chain.
* That the rule is what Nitro's own machine does in every case. Where they differ, the rule is that
  of the contracts: above all, a read of a batch past the last one that may be read fails, where
  Nitro's machine stops with the status "too far". `Blanc.Nitro.Wavm.Step` lists all differences.
* What happens to a call whose input is encoded in another way. The challenge manager encodes it as
  `proveOneStepInput` does.
-/
theorem proveOneStep_sound
    -- The verifier, and the call to it.
    {verifier : Verifier} {call : Jaune.Frame}
    -- What the dispute is about: the program and what it reads, the Bridge that is asked for the
    -- accumulators of messages, the number of the step, and the machine before it.
    {setting : Setting} {bridge : Address} {step : Nat} {machine : Machine}
    -- What the step needs from outside.
    {supply : Supply}
    -- The proof bytes, which may be any, and what the verifier returns.
    {proof output : Bytes}
    -- The verifier is asked to take this step. **Read** at the block of the call.
    (asked : verifier.AskedForStep call (proveOneStepInput setting bridge step machine proof))
    -- With this supply the rule gives a next machine. **Worked out** by running the machine.
    (defined : (machine.next setting step supply).isSome)
    -- The modules of the machine are within the limits of WebAssembly. **Proved** for every machine
    -- that a dispute comes to, if it is so for the program and for every module that it links
    -- (`Machine.wellFormed_next`).
    (wellFormed : machine.WellFormed)
    -- The Bridge tells the truth. **Proved** for the Bridge of Arbitrum One (`Bridge.isTruthful`),
    -- if its contracts are in place and have the accumulators of the setting, which is **read**.
    (bridgeIsTruthful : BridgeIsTruthful verifier setting bridge call)
    -- No hash function and no commitment of a blob is broken in this call. **Virtually certain**,
    -- if the setting has the right blob for each hash, which is **read**.
    (cryptographyHolds : CryptographyHolds setting machine supply call)
    -- The verifier has returned `output`. **Read** from the result of the call.
    (returned : replyBytes? (outcome call) = some output) :
    -- It is the commitment of the machine that the rule gives, with some 12 bytes in front of the
    -- sender's address if the supply is a delayed message.
    ∃ padding,
      (machine.next setting step (supply.withSenderPadding padding)).map Machine.hash =
        some output := by
  sorry

/-! ## The right result for the right proof -/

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

/--
An honest party can always make a verifier return the commitment of the machine after the step. The
call to send is spelled out: its input is `proveOneStepInput` with the proof `Machine.witness`. A
transaction has room for it (`honest_step_fits`).

So the challenge manager confirms the right edge when the honest party asks for it
(`right_edge_is_confirmed`).

## What it does not say

* What the party has to know. It needs the whole machine before the step, the preimage, message or
  module that the step reads, and a KZG proof for a word of a blob.
* That a step can be proved which reads a Keccak-256 or SHA-256 preimage from after its end. The
  rule gives no bytes for such a read, and both verifiers revert. `Machine.PreimageIsProvable`
  leaves it out.
* What the challenge manager itself needs, for its own gas and for the rest of its input.
-/
theorem proveOneStep_complete
    -- The verifier, and the call to it.
    {verifier : Verifier} {call : Jaune.Frame}
    -- What the dispute is about: the program and what it reads, the Bridge that is asked for the
    -- accumulators of messages, the number of the step, and the machine before it.
    {setting : Setting} {bridge : Address} {step : Nat} {machine : Machine}
    -- What the step needs from outside, and the machine that the rule then gives.
    {supply : Supply} {after : Machine}
    -- What the point evaluation precompile checks if the step reads a blob.
    {blobProof : Bytes}
    -- The verifier is asked to take this step, with the proof bytes of an honest party. The input
    -- is **chosen**, and the rest is **read** at the block of the call.
    (asked : verifier.AskedForStep call (proveOneStepInput setting bridge step machine
      (machine.witness step supply blobProof).bytes))
    -- The rule gives this next machine. **Worked out** by running the machine.
    (rule : machine.next setting step supply = some after)
    -- The modules of the machine are within the limits of WebAssembly, and everything in them has a
    -- number of 32 bits. **Proved** for every machine that a dispute comes to, if it is so for the
    -- program and for every module that it links (`Machine.fits_next`).
    (sizes : machine.WellFormed ∧ machine.IndicesFit)
    -- What the step reads can be proved.
    (readable :
      -- The Bridge gives its accumulators. **Proved** for the Bridge of Arbitrum One if it has the
      -- message, which is **read** (`Bridge.answers`).
      BridgeAnswers verifier setting bridge supply.AsksAbout call ∧
        -- So can the preimage. **Worked out** from the machine and the preimage.
        machine.PreimageIsProvable step supply blobProof)
    -- Keccak-256 has no collision among the strings that are hashed for the two commitments.
    -- **Virtually certain**, and **worked out** by whoever has both machines.
    (noCollision : NoKeccakCollision (machine.commitment.hashed ++ after.commitment.hashed))
    -- The call has the resources for the step. They are **chosen** with the call.
    (resources :
      -- It has enough gas, though no more than 64 bits can count.
      (verifier.stepGas (machine.witness step supply blobProof).bytes.length ≤ call.message.gas ∧
          call.message.gas < 2 ^ 64) ∧
        -- It has room for the calls inside it: to a prover, to the Bridge, and to the
        -- implementation of the Bridge.
        3 ≤ call.message.context.depthLeft) :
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
      wordOf globalState.inboxPosition.toNat ++ wordOf globalState.positionInMessage.toNat ++
      wordOf status

/--
Whatever a verifier returns for the commitment of a machine that has finished or failed is the
commitment of this machine, and 10,000 gas is enough to get it.

A dispute between two assertions starts from two such commitments, which the challenge manager asks
the verifier for (`layer_zero_end_is_right`).

## What it does not say

* What the verifier does if it is asked about a machine that is still running, or if a number of the
  global state has more than 64 bits. It reverts (`getMachineHash_refuses`).
-/
theorem getMachineHash_correct
    -- The verifier, and the call to it.
    {verifier : Verifier} {call : Jaune.Frame}
    -- The machine: its global state, and whether it has failed.
    {globalState : GlobalState} {failed : Bool}
    -- The verifier is asked about it. The status is 1 if it has finished and 2 if it has failed.
    -- The input is **chosen**, and the rest is **read** at the block of the call.
    (asked : verifier.Asked call (getMachineHashInput (if failed then 2 else 1) globalState)) :
    -- This is its commitment.
    let hash := (if failed then Machine.errored globalState else .finished globalState).hash
    -- Nothing else is ever returned.
    (∀ output, replyBytes? (outcome call) = some output → output = hash) ∧
      -- It is returned if there is enough gas.
      (10000 ≤ call.message.gas → ReturnsWithin 10000 call.message (outcome call) hash) := by
  sorry

end Blanc.Nitro
