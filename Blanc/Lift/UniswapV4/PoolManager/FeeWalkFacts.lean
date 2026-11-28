import Blanc.Lift.UniswapV4.PoolManager.WalkCore
import Blanc.Uniswap.V4.Proof.FeeAccrual

/-!
# The walk side's bytecode facts for F11, as instances of the fee-accrual statements

Instances of the walk-owned Props of `Blanc/Uniswap/V4/Proof/FeeAccrual.lean`, from `WalkCore`.
This module cannot be imported beside `WalkFacts`: `FeeAccrual.lean` and `SolvencyInterface.lean`
both declare `Blanc.V4.Proof.ManagerEntryNotCallStatement`.

* `fee_entryNotCall : ManagerEntryNotCallStatement` (as stated);
* `fee_entryNotFinish : ManagerEntryNotFinishStatement` (as stated);
* `fee_updatePrefix_of_ran`: `UpdatePrefixStatement`'s conclusion under the extra antecedent that
  the before-callback, if there is one, ran code (the nearest form; a callback that finished at
  entry is the case not covered).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.V4.Proof

/-- **`ManagerEntryNotCallStatement`** (F11): a manager frame's first node does not call out. -/
theorem fee_entryNotCall : ManagerEntryNotCallStatement :=
  fun _ hF => managerFrame_entry_not_call hF

/-- **`ManagerEntryNotFinishStatement`** (F11): a manager frame's first node does not finish it. -/
theorem fee_entryNotFinish : ManagerEntryNotFinishStatement :=
  fun _ hF => managerFrame_entry_not_finish hF

/-- **`UpdatePrefixStatement`, nearest form**: as stated, with the extra antecedent that the
before-callback, if any, ran code. Without it, the open case is a callback that finished at entry
(a precompile or a code-less hook): the update node then follows that call, and the walk would need
that such a call keeps the caller's storage (a `CALL` step's checkpoint world and `enter_keeps`'
success world, the latter under `Protected manager` at the call's world, which no frame-level fact
gives). -/
theorem fee_updatePrefix_of_ran :
    ∀ (F : Frame.Run.Node) (sel : Nat) (prev : Option Frame.Run.Node) (n u : Frame.Run.Node),
      ManagerFrame F → Frame.rawFinished F.exit = true →
      IsUpdateStart F sel prev n → updateNode F sel = some u →
      (∀ c, beforeCall F sel = some c → Blanc.Chain.IsRanCall c = true) →
      ∀ k, Blanc.Chain.sload Blanc.V4.manager (nodeWorldN u) k = Blanc.Chain.sload Blanc.V4.manager (nodeWorldN n) k :=
  fun _ _ _ _ _ hF _ hst hu hran _ => by rw [managerFrame_updatePrefix_of_ran hF hst hu hran]

end Blanc.Lift.UniswapV4.PoolManager
