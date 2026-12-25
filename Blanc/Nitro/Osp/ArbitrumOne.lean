import Blanc.Nitro.Osp.Bridge
import Blanc.Nitro.Osp.Headline

/-!
# The verifiers with the Bridge of Arbitrum One

Internal: the premise of `proveOneStep_sound` about the Bridge, settled by the theorem about the
Bridge's own code.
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

end Blanc.Nitro
