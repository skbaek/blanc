import Blanc.Uniswap.V4.Proof.BookFacts
import Blanc.Chain.ScanFramesFacts

/-!
# The history invariant at the root, unconditionally (H9)

`histInv_root_token` and `histInv_root_ether` (`BookFacts.lean`) were proved from one stated scan
fact, `ScanQuietRootStatement`. History part C proved its general form, `Blanc.Chain.scan_quiet`
(`Blanc/Chain/ScanFramesFacts.lean`); this module connects the two. Goal `blanc-uniswap-line-v1`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- At a place where the manager is rooted, the token scan has no open or just-closed manager site. -/
theorem scanQuietRoot : ScanQuietRootStatement :=
  fun hist tok bal p hr => scan_quiet manager managerCode OwnerOnly hist p hr manager tok bal p.val

/-- **H9 for a token**: the history invariant holds at the root. -/
theorem histInv_root_token' : HistInvRootTokenStatement := histInv_root_token scanQuietRoot

/-- **H9 for ether**: the history invariant holds at the root. -/
theorem histInv_root_ether' : HistInvRootEtherStatement := histInv_root_ether scanQuietRoot

end Blanc.V4.Proof
