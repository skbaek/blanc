import Blanc.Composition.Uniswap.V4.Proof.IntegrityApprovalEntries
import Blanc.Composition.Uniswap.V4.Proof.IntegrityPermitEntries
import Blanc.Composition.Uniswap.V4.Proof.IntegrityTransfers
import Blanc.Composition.Uniswap.V4.Proof.IntegritySubscribe
import Blanc.Composition.Uniswap.V4.Proof.IntegrityModifyCalls
import Blanc.Composition.Uniswap.V4.Proof.IntegrityMulticall
import Blanc.Composition.Uniswap.V4.Proof.IntegrityInitializePool

/-!
# The frame rules (rows B2a to B2h, assembled)

Goal `blanc-uniswap-line-v1`, D14. `posmFrameRules_of_rows` (`IntegrityInterface`, section 7) puts
the seven rows' parts of `PosmFrameRules` together; this module gives it the rows proved on the
deployed position manager:

* B2a `approval_entries_frame_rules`, B2b `permit_entries_frame_rules`,
  B2c `transfer_entries_frame_rules`, B2d `subscribe_entries_frame_rules`,
  B2e/B2f `rowB2ef_frameRules`, B2h `multicall_frame_rules`, B2g `other_entry_frame_rules`.
-/

namespace Blanc.V4.Proof

open Blanc.V4.Headline

/-- **The frame rules**, of every frame of the position manager, with no premise. -/
theorem posmFrameRules : PosmFrameRules :=
  posmFrameRules_of_rows approval_entries_frame_rules permit_entries_frame_rules
    transfer_entries_frame_rules subscribe_entries_frame_rules rowB2ef_frameRules
    multicall_frame_rules other_entry_frame_rules

end Blanc.V4.Proof
