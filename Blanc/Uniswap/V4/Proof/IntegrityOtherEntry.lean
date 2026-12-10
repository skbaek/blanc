import Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites
import Blanc.Uniswap.V4.Proof.IntegrityExternalViews
import Blanc.Uniswap.V4.Proof.IntegrityFallback
import Blanc.Uniswap.V4.Proof.IntegrityViews

/-! # The deployed selector partition for the remaining position-manager entries -/

namespace Blanc.V4.Proof

open Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites
open Blanc.Lift.UniswapV4.PositionManager.FallbackDispatch
open Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites

/-- The two Permit2 forwarders and the initializer are the remaining named selectors in B2g. -/
def residualB2gSelectors : List Nat :=
  [Entry.permit.selector, Entry.permitBatch.selector, Entry.initializePool.selector]

/-- Every selector a row of the frame rules licenses (rows B2a–B2f and B2h). -/
def rowSelectors : List Nat := rowB2a ++ rowB2b ++ rowB2c ++ rowB2d ++ rowB2ef ++ rowB2h

/-- **The deployed dispatch's selectors**: each is a row's, a call-free view's, an external-call
view's, or a residual B2g entry's. -/
theorem dispatchPartition :
    dispatchedSelectors.all (fun s => rowSelectors.contains s ||
      Blanc.Lift.UniswapV4.PositionManager.ViewSites.selectors.contains s ||
      [View.tokenURI.selector, View.positionLiquidity.selector].contains s ||
      residualB2gSelectors.contains s) = true := by decide +kernel

/-- The fallback, the call-free views, and both external-call views reduce the whole B2g row
to the three concrete residual entries. -/
theorem other_entry_rules_of_residual
    (residual : PosmFrameRulesOn (· ∈ residualB2gSelectors)) : PosmFrameRulesOn OtherEntry := by
  intro F other
  by_cases named : entrySelector F ∈ dispatchedSelectors
  · have classified := List.all_eq_true.mp dispatchPartition _ named
    simp only [Bool.or_eq_true, List.contains_iff_mem] at classified
    have excluded : entrySelector F ∉ rowSelectors := by
      simpa only [OtherEntry, rowSelectors, List.mem_append, not_or, and_assoc] using other
    rcases classified with ⟨⟨outside | view⟩ | external⟩ | remaining
    · exact (excluded outside).elim
    · exact view_frame_rules F view
    · exact external_views_frame_rules F external
    · exact residual F remaining
  · exact fallback_frame_rules F named

end Blanc.V4.Proof
