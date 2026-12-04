import Blanc.Uniswap.V4.Proof.RuleBookExecution
import Blanc.Uniswap.V4.Proof.OwedCodeRoot
import Blanc.Chain.RootCallerCode

/-!
# The manager sends no transaction: `v4_no_manager_root_caller`

Goal `blanc-uniswap-line-v1`, unit F6. From the manager's root on, no outermost open frame has the
manager as its caller. The contract-neutral fact is `Blanc.Chain.rooted_no_root_caller`: a
transaction's sender has a nonzero nonce from its fee preparation on and code no longer than a
delegation designator (admission, authorisations and every point of the root keep it so), while a
system call's caller is the system address. The manager's runtime is longer than a designator and
steady, so the manager is neither, whether the transaction starts at or after the root or the root
lies inside it (the manager deployed within a transaction its own address would have sent).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open private managerCode_size_gt_designator from Blanc.Uniswap.V4.Proof.EtherNextOuter

/-- **No top-level frame from the manager's root on has the manager as its caller.** -/
theorem v4_no_manager_root_caller_holds : v4_no_manager_root_caller :=
  fun hist hcov p rooted =>
    rooted_no_root_caller managerCode_size_gt_designator (by decide +kernel) hist hcov.noStateGas p rooted

/-- **The draft F6 statement**, from the frozen F4 theorem, the static fact and the self-transfer
obligation. -/
theorem v4_solvent_by_rules_of_static_selfTransfer (staticKeeps : ScanStaticKeepsStatement)
    (selfTransfer : v4_self_transfer_quiet) : v4_solvent_by_rules :=
  v4_solvent_by_rules_of_obligations v4_no_manager_root_caller_holds staticKeeps selfTransfer

end Blanc.V4.Proof
