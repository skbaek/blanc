import Blanc.Nitro.Osp.Programs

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

/-! ## No wrong result -/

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
  exact sound_of_checked verifier.onlyChecked Check.isSound asked defined wellFormed
    bridgeIsTruthful cryptographyHolds returned

/-! ## The right result for the right proof -/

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
      -- The Bridge gives its accumulators. **Proved** for the Bridge of Arbitrum One
      -- (`Bridge.answers`), if its contracts are in place and have the accumulators of the setting
      -- and the message, and its admin is not the one that asks. All this is **read**.
      BridgeAnswers verifier setting bridge supply call ∧
        -- So can the preimage. **Worked out** from the machine and the preimage.
        machine.PreimageIsProvable step supply blobProof)
    -- Keccak-256 has no collision among the strings that are hashed for the two commitments.
    -- **Virtually certain**, and **worked out** by whoever has both machines.
    (noCollision : NoKeccakCollision (machine.commitment.hashed ++ after.commitment.hashed))
    -- The call has the resources for the step. They are **chosen** with the call.
    (resources :
      -- It has enough gas. Ethereum counts gas in 64 bits, so no call has more than that.
      (verifier.stepGas (machine.witness step supply blobProof).bytes.length ≤ call.message.gas ∧
          call.message.gas < 2 ^ 64) ∧
        -- It has room for the calls inside it: to a prover, to the Bridge, and to the
        -- implementation of the Bridge.
        3 ≤ call.message.context.depthLeft) :
    -- The verifier returns the commitment of this machine, and uses no more gas than that.
    ReturnsWithin (verifier.stepGas (machine.witness step supply blobProof).bytes.length)
      call.message (outcome call) after.hash := by
  exact complete_of_checked verifier.returnsChecked Check.isComplete asked rule sizes readable
    noCollision resources

/-! ## The commitments that a dispute starts from -/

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
  cases verifier with
  | deployed => exact Deployed.getMachineHash_correct asked
  | native => exact Native.getMachineHash_correct asked

end Blanc.Nitro
