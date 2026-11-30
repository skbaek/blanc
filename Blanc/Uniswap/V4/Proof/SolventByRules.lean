import Blanc.Uniswap.V4.Proof.NoRootCaller
import Blanc.Uniswap.V4.Proof.SelfTransferQuiet

/-!
# F6: v4 solvency under token rules, proved (`v4_solvent_by_rules_holds`)

Goal `blanc-uniswap-line-v1`, outcome F6. `v4_solvent_by_rules` (`Blanc/Uniswap/V4/RuleBook.lean`)
follows from the three obligations of `v4_solvent_by_rules_of_obligations`: no root frame is sent
from the manager (`v4_no_manager_root_caller_holds`), a static scan entry keeps the token's storage
(`Blanc.Chain.scan_static_keeps`), and the manager's transfer to itself writes no storage
(`v4_self_transfer_quiet_holds`). The statement is not frozen; it is put to the user with its
pre-freeze sheet.
-/

namespace Blanc.V4.Proof

open Blanc.V4

/-- F6 holds: the manager's balance of a token that obeys the rule book on the manager's account
covers the obligations at every observed, locked place after the manager's root. -/
theorem v4_solvent_by_rules_holds : v4_solvent_by_rules :=
  v4_solvent_by_rules_of_noRoot v4_no_manager_root_caller_holds

end Blanc.V4.Proof
