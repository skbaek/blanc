import Blanc.Chain.HistoryFrames
import Blanc.Uniswap.V4.Proof.OwedStatic

/-!
# Frame sizes and the history side of the solvency interface

Jaune's gas bounds apply to every frame entered in a covered history, including
ones later rolled back. They supply the frame-size obligation and combine with
the static-balance theorem to discharge `HistoryOwedFacts`.
-/

namespace Blanc.V4.Proof.Owed

open Blanc.Chain

/-- Every manager frame named by the history meets the walk's size requirements. -/
theorem frame_sized : FrameSizedStatement := by
  intro hist hcov p j v _ _ hv hstart _
  obtain ⟨hcalldata, hreplies⟩ := hist.frame_start_sizes hcov.noStateGas hv hstart
  exact ⟨hcalldata.trans (by decide), hreplies⟩

/-- Both history obligations of the solvency interface follow from the history. -/
theorem history_owed_facts : HistoryOwedFacts := ⟨frame_sized, static_balance_kept⟩

end Blanc.V4.Proof.Owed
