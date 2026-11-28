import Blanc.Lift.UniswapV4.PoolManager.WalkCore
import Blanc.Uniswap.V4.Proof.SolvencyInterface

/-!
# The walk side's bytecode facts for F4, as instances of the solvency interface's statements

Instances of the code-fact Props of `Blanc/Uniswap/V4/Proof/SolvencyInterface.lean` (section 4),
from `WalkCore`. The fee-accrual interface's versions are in `FeeWalkFacts` (its
`ManagerEntryNotCallStatement` has the same name as this file's target, so the two interfaces
cannot be imported together).

* `solvency_entryNotCall : ManagerEntryNotCallStatement` (as stated);
* `solvency_resumeNotCall : ManagerResumeNotCallStatement` (as stated, for every manager frame,
  stopping or not, through the instruction-start invariant).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.V4.Proof

/-- **`ManagerEntryNotCallStatement`** (F4): a manager frame's first node does not call out. -/
theorem solvency_entryNotCall : ManagerEntryNotCallStatement :=
  fun _ hF => managerFrame_entry_not_call hF

/-- **`ManagerResumeNotCallStatement`** (F4): in a manager frame, the node after a call does not
call out. -/
theorem solvency_resumeNotCall : ManagerResumeNotCallStatement :=
  fun _ hF => managerFrame_resume_not_call hF

end Blanc.Lift.UniswapV4.PoolManager
