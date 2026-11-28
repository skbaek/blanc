import Blanc.Lift.UniswapV4.PoolManager.WalkCore
import Blanc.Uniswap.V4.Proof.FeeAccrual

/-!
# The walk side's bytecode facts for F11, as instances of the fee-accrual statements

Instances of the walk-owned Props of `Blanc/Uniswap/V4/Proof/FeeAccrual.lean`, from `WalkCore`.
This module cannot be imported beside `WalkFacts`: `FeeAccrual.lean` and `SolvencyInterface.lean`
both declare `Blanc.V4.Proof.ManagerEntryNotCallStatement`.

* `fee_entryNotCall : ManagerEntryNotCallStatement` (as stated);
* `fee_entryNotFinish : ManagerEntryNotFinishStatement` (as stated).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.V4.Proof

/-- **`ManagerEntryNotCallStatement`** (F11): a manager frame's first node does not call out. -/
theorem fee_entryNotCall : ManagerEntryNotCallStatement :=
  fun _ hF => managerFrame_entry_not_call hF

/-- **`ManagerEntryNotFinishStatement`** (F11): a manager frame's first node does not finish it. -/
theorem fee_entryNotFinish : ManagerEntryNotFinishStatement :=
  fun _ hF => managerFrame_entry_not_finish hF

end Blanc.Lift.UniswapV4.PoolManager
