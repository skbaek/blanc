import Blanc.Chain.NoFaultPrecompile
import Blanc.Chain.NoFaultSpawn
import Blanc.Chain.NoFaultRun

/-! # A spawned child never ends in a fault of the model

On a fork without state gas, the child result a caller receives from a frame that `step` spawns,
running arbitrary code at any address, is a result (success, revert or exceptional halt, out of
gas included), never a Jaune `Fault`. The two entry premises of `Blanc.Chain.NoFaultRun` are
discharged here: funded spawns (`Blanc.Chain.NoFaultSpawn`) and benign precompiles
(`Blanc.Chain.NoFaultPrecompile`).

For unification with the subscriber premise of the position manager's proofs (`SubscriberReturns a`
at `Blanc/Lift/UniswapV4/PositionManager/GasUnsubscribe.lean` on origin/codex/v4-withdrawal-returns,
which ranges over every frame and is refuted for every address): `SpawnedChildReturns a` adds
the spawning step and the fork premise, both of which that use site has (`notify_step` and the
manager forks' `stateGas = none`). -/

namespace Blanc.Chain

open Jaune

theorem precompilesBenign : PrecompilesBenign := runPrecompile_ne_error

theorem spawnFunded : SpawnFunded := fun _ _ _ _ hn hs => step_spawn_transfer_ok hn hs

/-- Every child that `step` spawns at the code address `a`, on a fork without state gas, ends in
a result rather than a fault of the model. -/
def SpawnedChildReturns (a : Address) : Prop :=
  ∀ (r : Frame.Running) (child : Frame) (p : Pending) (pc : Nat) (x : Except Fault Frame.Result),
    step r = .ok (.spawn child p pc) → child.message.codeAddress = some a →
      r.context.block.rules.stateGas = none → Frame.ChildResult child x → ∃ res, x = .ok res

/-- **A spawned child returns, at every address.** -/
theorem spawnedChildReturns (a : Address) : SpawnedChildReturns a :=
  fun _ _ _ _ _ hs _ hn hc => spawnedChild_returns_of precompilesBenign spawnFunded hs hn hc

end Blanc.Chain
