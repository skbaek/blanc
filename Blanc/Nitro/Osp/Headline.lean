import Blanc.Nitro.Osp.Programs

/-!
# A WAVM step at the verifier call

The disputed step starts at a machine that both parties have committed to. The verifier sees its
hash and a proof. The reader can check a proposed step by evaluating `Machine.next` on the chosen
machine, setting and supply. A proof about the call does not authenticate a disputed history.

The deployed contracts are covered from Cancun through BPO2, and the native program from Osaka
through BPO2. The labels below say how to check each premise.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Chain.CallView

/-! ## No wrong result -/

/--
For any proof bytes and any gas, a successful call returns the hash of a permitted next machine.

The delayed inbox leaves the twelve sender-padding bytes at offsets **[1, 13)** unauthenticated.
Either verifier can copy any values there if the 32-byte read overlaps that interval. In every
other case the hash is unique (`proveOneStep_sound_exact`). The inclusion check in
`confirmed_edge_is_right` relates that answer to a leaf of a disputed history.

## Limits

* The result applies when the rule defines a step. It assumes neither that a proof parses nor that
  the call succeeds. It does not establish that the supplied history or external data is genuine.
* At or beyond `maxInboxMessagesRead`, a sequencer read gives `ERRORED` with cothread recovery
  when a recovery PC is set. Nitro Rust instead gives `TooFar` without recovery.
* No offset bound is assumed for Keccak-256 or SHA-256. Past the end the verifiers revert, where
  Nitro Rust and whitepaper §4.1.1 give zero bytes.
* The ABI input is `proveOneStepInput`. The deployed forks run from Cancun through BPO2 and the
  native forks from Osaka through BPO2. Amsterdam is excluded.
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
    -- The **chosen** machine and supply give a step. Check by evaluating `Machine.next`.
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
With the stated gas and call depth, a verifier given `Machine.witness` inside `proveOneStepInput`
returns the next machine's hash. For the canonical delayed message, `proveOneStep_complete_delayed`
sets the twelve bytes at **[1, 13)** to zero. Both verifiers also accept other padding.

## Limits

* An honest party needs the machine and the external data for this step. For Keccak-256 and
  SHA-256, `Machine.PreimageIsProvable` requires **offset ≤ preimage length**. Farther reads
  revert, although Nitro Rust and whitepaper §4.1.1 give zero bytes. Reads past a message or
  at or beyond byte 131,072 of a blob stay covered. The blob still needs a valid 192-byte proof.
* A sequencer read at or beyond `maxInboxMessagesRead` gives `ERRORED`, with recovery when a
  recovery PC is set. Nitro Rust gives `TooFar` without recovery.
* The gas bound begins at the verifier. `honest_step_fits` separately bounds the input and call
  for supplies up to 131,072 bytes and blob proofs up to 192 bytes. The caller needs its own gas
  and data. A transaction whose calldata floor exceeds the gas cap cannot reach the verifier.
  The inclusion check in `right_edge_is_confirmed` still needs the path in the disputed history.
* The deployed forks run from Cancun through BPO2 and the native forks from Osaka through BPO2.
  Amsterdam is excluded.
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
    -- The **chosen** next machine agrees with the result of evaluating `Machine.next`.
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
        -- Check the **chosen** preimage and proof with `Machine.PreimageIsProvable`.
        machine.PreimageIsProvable step supply blobProof)
    -- The two commitments use distinct hashes for distinct inputs and avoid reserved hashes.
    -- **Virtually certain**. Compare the hashes of the listed strings to check directly.
    (noCollision : NoKeccakCollision (machine.commitment.hashed ++ after.commitment.hashed))
    -- The call has the resources for the step. They are **chosen** with the call.
    (resources :
      -- It has enough gas. Ethereum counts gas in 64 bits, so no call has more than that.
      (verifier.stepGas (machine.witness step supply blobProof).bytes.length ≤ call.message.gas ∧
          call.message.gas < 2 ^ 64) ∧
        -- It has room to call the Bridge and its implementation. The deployed entry also
        -- calls a prover.
        verifier.stepDepth ≤ call.message.context.depthLeft) :
    -- The verifier returns the commitment of this machine, and uses no more gas than that.
    ReturnsWithin (verifier.stepGas (machine.witness step supply blobProof).bytes.length)
      call.message (outcome call) after.hash := by
  exact complete_of_checked verifier.returnsChecked Check.isComplete asked rule sizes readable
    noCollision resources

/-! ## The commitments that a dispute starts from -/

/--
For a finished or errored machine, any returned value is its commitment. With at least 10,000 gas
the call succeeds within that budget. `layer_zero_end_is_right` uses this answer for a history
endpoint.

## Limits

* The call uses a canonical encoding. `getMachineHash_refuses` excludes a successful reply for
  a running machine, an invalid status or an out-of-range 64-bit field.
* This does not validate a history. It covers Cancun through BPO2 for the deployed contracts
  and Osaka through BPO2 for the native program. Amsterdam is excluded.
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
