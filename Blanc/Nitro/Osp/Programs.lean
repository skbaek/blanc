import Blanc.Nitro.Check.Sound
import Blanc.Nitro.Deployed.Frame
import Blanc.Nitro.Osp.Native.Frame
import Blanc.Nitro.Osp.Native.Getters
import Blanc.Nitro.Osp.Reduction

/-!
# What is known of the two programs

Internal. Each program does what the shared model does. The headlines follow from this and from what
is proved of the model.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Chain.CallView

/-! ## The deployed verifier -/

namespace Deployed

/-- The five contracts do what the model does when a step is to be proved. -/
theorem entryChecks : EntryChecks := by
  sorry

variable {call : Jaune.Frame}

/-- `getMachineHash_correct` for the deployed verifier. -/
theorem getMachineHash_correct {globalState : GlobalState} {failed : Bool}
    (asked : Verifier.deployed.Asked call
      (getMachineHashInput (if failed then 2 else 1) globalState)) :
    let hash := (if failed then Machine.errored globalState else .finished globalState).hash
    (∀ output, replyBytes? (outcome call) = some output → output = hash) ∧
      (10000 ≤ call.message.gas → ReturnsWithin 10000 call.message (outcome call) hash) := by
  sorry

/-- `getMachineHash_refuses` for the deployed verifier. -/
theorem getMachineHash_refuses {blockHash sendRoot inboxPosition positionInMessage status : U256}
    (asked : Verifier.deployed.Asked call (callData "getMachineHash(((bytes32[2],uint64[2]),uint8))"
      (blockHash.toBytes ++ sendRoot.toBytes ++ inboxPosition.toBytes ++
        positionInMessage.toBytes ++ status.toBytes)))
    (returned : (replyBytes? (outcome call)).isSome) :
    inboxPosition.toNat < 2 ^ 64 ∧ positionInMessage.toNat < 2 ^ 64 ∧
      (status.toNat = 1 ∨ status.toNat = 2) := by
  sorry

/-- `getStartMachineHash_correct` for the deployed verifier. -/
theorem getStartMachineHash_correct {setting : Setting} {globalState : GlobalState}
    (asked : Verifier.deployed.Asked call (getStartMachineHashInput setting globalState)) :
    let hash := (setting.start globalState).hash
    (∀ output, replyBytes? (outcome call) = some output → output = hash) ∧
      (20000 ≤ call.message.gas → ReturnsWithin 20000 call.message (outcome call) hash) := by
  sorry

end Deployed

/-! ## The native verifier -/

/-- The native program does what the model does when a step is to be proved. -/
theorem Native.stepChecks : Native.StepChecks := by
  sorry

/-! ## Both -/

/-- A verifier returns only what the model gives. -/
theorem Verifier.onlyChecked : ∀ verifier : Verifier, verifier.OnlyChecked
  | .deployed => Deployed.entryChecks.onlyChecked
  | .native => Native.stepChecks.onlyChecked

/-- A verifier returns what the model gives for an honest proof. -/
theorem Verifier.returnsChecked : ∀ verifier : Verifier, verifier.ReturnsChecked
  | .deployed => Deployed.entryChecks.returnsChecked
  | .native => Native.stepChecks.returnsChecked

end Blanc.Nitro
