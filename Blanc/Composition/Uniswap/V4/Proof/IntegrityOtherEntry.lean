import Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites
import Blanc.Composition.Uniswap.V4.Proof.IntegrityExternalViews
import Blanc.Composition.Uniswap.V4.Proof.IntegrityFallback
import Blanc.Composition.Uniswap.V4.Proof.IntegrityViews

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

/-- **The B2g case split**, for any property of frames: the call-free views, the two external-call
views, the three residual entries, and the fallback cover every entry selector outside the rows. -/
theorem otherEntry_of_parts {P : Jaune.Frame.Run.Node → Prop}
    (views : ∀ F : Jaune.Frame.Run.Node,
      entrySelector F ∈ Blanc.Lift.UniswapV4.PositionManager.ViewSites.selectors → P F)
    (external : ∀ F : Jaune.Frame.Run.Node,
      entrySelector F ∈ [View.tokenURI.selector, View.positionLiquidity.selector] → P F)
    (residual : ∀ F : Jaune.Frame.Run.Node, entrySelector F ∈ residualB2gSelectors → P F)
    (fallback : ∀ F : Jaune.Frame.Run.Node, entrySelector F ∉ dispatchedSelectors → P F) :
    ∀ F : Jaune.Frame.Run.Node, OtherEntry (entrySelector F) → P F := by
  intro F other
  by_cases named : entrySelector F ∈ dispatchedSelectors
  · have classified := List.all_eq_true.mp dispatchPartition _ named
    simp only [Bool.or_eq_true, List.contains_iff_mem] at classified
    have excluded : entrySelector F ∉ rowSelectors := by
      simpa only [OtherEntry, rowSelectors, List.mem_append, not_or, and_assoc] using other
    rcases classified with ⟨⟨outside | view⟩ | external'⟩ | remaining
    · exact (excluded outside).elim
    · exact views F view
    · exact external F external'
    · exact residual F remaining
  · exact fallback F named

/-- The fallback, the call-free views, and both external-call views reduce the whole B2g row
to the three concrete residual entries. -/
theorem other_entry_rules_of_residual
    (residual : PosmFrameRulesOn (· ∈ residualB2gSelectors)) : PosmFrameRulesOn OtherEntry :=
  otherEntry_of_parts view_frame_rules external_views_frame_rules residual fallback_frame_rules

/-- The B2g row is quiet once the three residual entries are. -/
theorem other_entry_quiet_of_residual
    (residual : PosmQuietOn (· ∈ residualB2gSelectors)) : PosmQuietOn OtherEntry :=
  otherEntry_of_parts view_entries_quiet external_views_quiet residual fallback_entries_quiet

end Blanc.V4.Proof
