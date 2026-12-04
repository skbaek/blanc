import Blanc.Chain.CodeHistoryPlaces
import Blanc.Uniswap.V4.Proof.OwedCodeRoot

/-! Manager code at every point and visit of a covered history after a quiet root. -/

namespace Blanc.V4.Proof.Owed

open Jaune Blanc.Chain Blanc.Lift

/-- Both the stored-code and visit assertions hold at every place from the actual quiet root,
including points of subsequently rolled-back frames. -/
theorem manager_code_at_or_after_root (hist : History) (hcov : UnderManagerForks hist) (p j : hist.Place)
    (hr : ManagerRooted hist p) (hle : p ≤ j) : PointCode manager managerCode (hist.pt j) :=
  code_at_or_after_root hist hcov.noStateGas p j hr hle

/-- From the frozen rooted place on, every frame running as the manager executes the manager
runtime. -/
theorem manager_code_statement : ManagerCodeStatement := by
  intro hist hcov p j v hr hle hv ha
  exact ((manager_code_at_or_after_root hist hcov p j hr hle).2 v hv ha).1

/-- From the frozen rooted place on, the manager's stored code is present at every point. -/
theorem manager_stored_code_statement (hist : History) (hcov : UnderManagerForks hist) (p j : hist.Place)
    (hr : ManagerRooted hist p) (hle : p ≤ j) : ManagerCoded hist j :=
  (manager_code_at_or_after_root hist hcov p j hr hle).1

end Blanc.V4.Proof.Owed
