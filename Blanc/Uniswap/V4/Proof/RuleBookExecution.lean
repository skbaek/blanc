import Blanc.Uniswap.V4.Proof.V4Headlines
import Blanc.Uniswap.V4.Proof.ManagerCalls
import Blanc.Uniswap.V4.RuleBookProof
import Blanc.Uniswap.V4.RuleBookScan

/-!
# The F6 execution facts, reduced to two code obligations and one static-subtree fact

Goal `blanc-uniswap-line-v1`, unit F6. The draft F6 statement `v4_solvent_by_rules` (the user
accepted its formulation on 2026-11-29; it is not frozen) follows from the frozen F4 theorem and
`v4_rule_book_execution` (`solvent_by_rules_of`). Of `v4_rule_book_execution`, the scan facts are
proved from the history machinery (`RuleBook.scanFacts_of`) except for a token at the manager's own
address (`v4_self_transfer_quiet`) and for a static invocation (`ScanStaticKeepsStatement`, a
contract-neutral fact: storage is kept while a static entry is open). The call facts are proved
except for the top-level arm (`v4_manager_calls_of`). What remains:

* `v4_no_manager_root_caller`: no top-level frame open at a place from the manager's root on has
  the manager as its caller (a transaction's sender, or the system address);
* `v4_self_transfer_quiet`: while the manager's classified transfer to itself is the innermost
  token invocation, no transition that is not an undoing lowers the manager's balance;
* `ScanStaticKeepsStatement`.

Every non-static message the manager sends falls in the role classification
(`manager_call_classified`, from the frame-level `managerFrame_classified`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- The manager's call obligations on every span from its root. -/
def v4_manager_calls : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (B : RuleBook) (p q : hist.Place), ManagerRooted hist p →
    p ≤ q → B.CallFacts hist.points p.val q.val

/-- No top-level frame open at a place from the manager's root on has the manager as its caller:
the manager sends no transaction. -/
def v4_no_manager_root_caller : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (p : hist.Place), ManagerRooted hist p →
    ∀ k pt ctx, p.val ≤ k → hist.points[k]? = some pt → pt.openFrames.getLast? = some ctx →
      ctx.caller ≠ manager

/-- **The call facts**, from the classification theorem and the top-level obligation. -/
theorem v4_manager_calls_of (noRoot : v4_no_manager_root_caller) : v4_manager_calls :=
  fun hist hcov _ p _ rooted _ =>
    ⟨fun _ _ _ hp _ call hrec => manager_call_classified hcov rooted hp call hrec,
      fun k pt ctx hp _ hpt last => noRoot hist hcov p rooted k pt ctx hp hpt last⟩

/-- **The execution facts**, from the call facts, the self-transfer obligation and the static
fact. -/
theorem v4_rule_book_execution_of (calls : v4_manager_calls) (staticKeeps : ScanStaticKeepsStatement)
    (selfTransfer : v4_self_transfer_quiet) : v4_rule_book_execution :=
  fun hist hcov B p q rooted ordered =>
    ⟨calls hist hcov B p q rooted ordered, B.scanFacts_of hcov rooted ordered staticKeeps selfTransfer⟩

/-- **The draft F6 statement**, from the frozen F4 theorem, the two remaining code obligations and
the static fact. -/
theorem v4_solvent_by_rules_of_obligations (noRoot : v4_no_manager_root_caller)
    (staticKeeps : ScanStaticKeepsStatement) (selfTransfer : v4_self_transfer_quiet) :
    v4_solvent_by_rules :=
  solvent_by_rules_of v4_solvent_holds
    (v4_rule_book_execution_of (v4_manager_calls_of noRoot) staticKeeps selfTransfer)

end Blanc.V4.Proof
