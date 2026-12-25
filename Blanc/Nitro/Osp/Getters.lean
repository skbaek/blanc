import Blanc.Nitro.Osp.Headline

/-!
# The rest of what the two hash functions do

Internal. Both verifiers have a third function, `getStartMachineHash`, that Arbitrum's challenge
manager does not call. Its theorem says that the machine from which `Machine.next` starts a program
again is the one that the verifiers mean by a start. The other theorem completes
`getMachineHash_correct`.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Chain.CallView

/--
The input of `getStartMachineHash`: the commitment to a global state, and the root of the modules.
-/
def getStartMachineHashInput (setting : Setting) (globalState : GlobalState) : Bytes :=
  callData "getStartMachineHash(bytes32,bytes32)"
    (globalState.commitment.bytes ++ (modulesRoot setting.program).bytes)

/--
A verifier returns nothing but the commitment of the machine that starts the program, and with
20,000 gas it returns it.
-/
theorem getStartMachineHash_correct
    {verifier : Verifier} {call : Jaune.Frame} {setting : Setting} {globalState : GlobalState}
    (asked : verifier.Asked call (getStartMachineHashInput setting globalState)) :
    let hash := (setting.start globalState).hash
    (∀ output, replyBytes? (outcome call) = some output → output = hash) ∧
      (20000 ≤ call.message.gas → ReturnsWithin 20000 call.message (outcome call) hash) := by
  sorry

/--
`getMachineHash` returns nothing unless the two positions of the global state have 64 bits and the
machine has finished or failed.
-/
theorem getMachineHash_refuses
    {verifier : Verifier} {call : Jaune.Frame}
    {blockHash sendRoot inboxPosition positionInMessage status : U256}
    (asked : verifier.Asked call (callData "getMachineHash(((bytes32[2],uint64[2]),uint8))"
      (blockHash.toBytes ++ sendRoot.toBytes ++ inboxPosition.toBytes ++
        positionInMessage.toBytes ++ status.toBytes)))
    (returned : (replyBytes? (outcome call)).isSome) :
    inboxPosition.toNat < 2 ^ 64 ∧ positionInMessage.toNat < 2 ^ 64 ∧
      (status.toNat = 1 ∨ status.toNat = 2) := by
  sorry

end Blanc.Nitro
