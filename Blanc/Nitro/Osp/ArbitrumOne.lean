import Blanc.Nitro.Osp.Bridge
import Blanc.Nitro.Osp.Headline

/-!
# The verifiers with the Bridge of Arbitrum One

The premises of `proveOneStep_sound` and `proveOneStep_complete` about the Bridge, settled by the
theorems about the code of the Bridge of Arbitrum One. What is left of them is read on the chain.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Chain.CallView

/--
No proof bytes make a verifier return a wrong hash when it asks the Bridge of Arbitrum One. Nothing
is assumed of the Bridge but that its two contracts are in place. `accumulators` says what the
setting of the dispute is.
-/
theorem proveOneStep_sound_arbitrumOne
    {verifier : Verifier} {call : Jaune.Frame} {setting : Setting} {step : Nat} {machine : Machine}
    {supply : Supply} {proof output : Bytes}
    (asked : verifier.AskedForStep call
      (proveOneStepInput setting Bridge.address step machine proof))
    (defined : (machine.next setting step supply).isSome)
    (wellFormed : machine.WellFormed)
    (inPlace : Bridge.InPlace call.checkpoint.world)
    (accumulators : Bridge.Has setting call.checkpoint.world)
    (cryptographyHolds : CryptographyHolds setting machine supply call)
    (returned : replyBytes? (outcome call) = some output) :
    ∃ padding,
      (machine.next setting step (supply.withSenderPadding padding)).map Machine.hash =
        some output :=
  proveOneStep_sound asked defined wellFormed (Bridge.isTruthful asked.toAsked inPlace accumulators)
    cryptographyHolds returned

/--
An honest party can always make a verifier return the commitment of the machine after the step when
it asks the Bridge of Arbitrum One. Of the Bridge the party reads that its two contracts are in
place, that it has the message that the step reads, and that its admin is not the one that asks.
-/
theorem proveOneStep_complete_arbitrumOne
    {verifier : Verifier} {call : Jaune.Frame} {setting : Setting} {step : Nat} {machine : Machine}
    {supply : Supply} {after : Machine} {blobProof : Bytes}
    (asked : verifier.AskedForStep call (proveOneStepInput setting Bridge.address step machine
      (machine.witness step supply blobProof).bytes))
    (rule : machine.next setting step supply = some after)
    (sizes : machine.WellFormed ∧ machine.IndicesFit)
    (inPlace : Bridge.InPlace call.checkpoint.world)
    (accumulators : Bridge.Has setting call.checkpoint.world)
    (messages : supply.OnBridge call.checkpoint.world)
    (other : verifier.asker call.message.context.recipient ≠
      Lift.NitroOsp.Bridge.admin call.checkpoint.world Bridge.address)
    (provable : machine.PreimageIsProvable step supply blobProof)
    (noCollision : NoKeccakCollision (machine.commitment.hashed ++ after.commitment.hashed))
    (resources : (verifier.stepGas (machine.witness step supply blobProof).bytes.length ≤
      call.message.gas ∧ call.message.gas < 2 ^ 64) ∧
        verifier.stepDepth ≤ call.message.context.depthLeft) :
    ReturnsWithin (verifier.stepGas (machine.witness step supply blobProof).bytes.length)
      call.message (outcome call) after.hash :=
  proveOneStep_complete asked rule sizes
    ⟨Bridge.answers asked.toAsked inPlace accumulators messages other, provable⟩ noCollision
    resources

end Blanc.Nitro
