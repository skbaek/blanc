import Blanc.Uniswap.V4.Proof.V4Headlines
import Blanc.Uniswap.V4.RuleBookProof
import Blanc.Uniswap.V4.RuleBookScan

/-!
# The F6 execution facts, reduced to two code obligations and one static-subtree fact

Goal `blanc-uniswap-line-v1`, unit F6. The draft F6 statement `v4_solvent_by_rules` (the user
accepted its formulation on 2026-11-29; it is not frozen) follows from the frozen F4 theorem and
`v4_rule_book_execution` (`solvent_by_rules_of`). Of `v4_rule_book_execution`, the scan facts are
proved from the history machinery (`RuleBook.scanFacts_of`) except for a token at the manager's own
address (`v4_self_transfer_quiet`) and for a static invocation (`ScanStaticKeepsStatement`, a
contract-neutral fact: storage is kept while a static entry is open). What remains are facts about
the deployed code:

* `v4_manager_calls`: every non-static call the manager makes falls in the role classification,
  and no top-level frame from the root on has the manager as its caller (`RuleBook.CallFacts`);
* `v4_self_transfer_quiet`: while the manager's classified transfer to itself is the innermost
  token invocation, no transition that is not an undoing lowers the manager's balance.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- The manager's call obligations on every span from its root. -/
def v4_manager_calls : Prop :=
  ∀ (hist : History) (B : RuleBook) (p q : hist.Place), ManagerRooted hist p → p ≤ q →
    B.CallFacts hist.points p.val q.val

/-- **The execution facts**, from the two remaining code obligations and the static fact. -/
theorem v4_rule_book_execution_of (calls : v4_manager_calls) (staticKeeps : ScanStaticKeepsStatement)
    (selfTransfer : v4_self_transfer_quiet) : v4_rule_book_execution :=
  fun hist B p q rooted ordered =>
    ⟨calls hist B p q rooted ordered, B.scanFacts_of rooted ordered staticKeeps selfTransfer⟩

/-- **The draft F6 statement**, from the frozen F4 theorem, the two remaining code obligations and
the static fact. -/
theorem v4_solvent_by_rules_of_calls (calls : v4_manager_calls) (staticKeeps : ScanStaticKeepsStatement)
    (selfTransfer : v4_self_transfer_quiet) : v4_solvent_by_rules :=
  solvent_by_rules_of v4_solvent_holds (v4_rule_book_execution_of calls staticKeeps selfTransfer)

end Blanc.V4.Proof
