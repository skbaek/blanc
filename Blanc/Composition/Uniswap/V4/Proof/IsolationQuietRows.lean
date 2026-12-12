import Blanc.Composition.Uniswap.V4.Proof.IntegrityFrameRules
import Blanc.Composition.Uniswap.V4.Proof.IntegrityShell

/-!
# Every entry but the request's is quiet (WP5 part b, assembled)

Goal `blanc-uniswap-line-v1`, WP5 (request isolation). The rows' `*_quiet` facts put together:

* `posm_quiet_off_requests`: every frame of the position manager entered with a selector outside
  row B2e/B2f (the two shells and `unlockCallback`) writes no transient word and sends the
  manager neither `modifyLiquidity` nor `unlock`;
* `posm_sparesNextId_off_requests`: every such frame stores nothing to `nextTokenId` (slot 8)
  under the hash premise for its own preimages;
* `posm_noTStore_of_not_shell`: every frame of the position manager not entered by one of the two
  shells writes no transient word (`unlockCallback` by `callback_noTStore`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline

/-- **Every entry outside the request's row is quiet**, whatever the frame's exit. -/
theorem posm_quiet_off_requests : PosmQuietOn (· ∉ rowB2ef) := by
  intro F notRequest
  by_cases ha : entrySelector F ∈ rowB2a
  · exact approval_entries_quiet F ha
  by_cases hb : entrySelector F ∈ rowB2b
  · exact permit_entries_quiet F hb
  by_cases hc : entrySelector F ∈ rowB2c
  · exact transfer_entries_quiet F hc
  by_cases hd : entrySelector F ∈ rowB2d
  · exact subscribe_entries_quiet F hd
  by_cases hh : entrySelector F ∈ rowB2h
  · exact multicall_quiet F hh
  exact other_entry_quiet F ⟨ha, hb, hc, hd, notRequest, hh⟩

/-- **Every entry outside the request's row stores nothing to `nextTokenId`**, under the hash
premise for the frame's own preimages, whatever the frame's exit. -/
theorem posm_sparesNextId_off_requests : PosmSparesNextIdOn (· ∉ rowB2ef) := by
  intro F notRequest
  by_cases ha : entrySelector F ∈ rowB2a
  · exact approval_entries_sparesNextId F ha
  by_cases hb : entrySelector F ∈ rowB2b
  · exact permit_entries_sparesNextId F hb
  by_cases hc : entrySelector F ∈ rowB2c
  · exact transfer_entries_sparesNextId F hc
  by_cases hd : entrySelector F ∈ rowB2d
  · exact subscribe_entries_sparesNextId F hd
  by_cases hh : entrySelector F ∈ rowB2h
  · exact multicall_sparesNextId F hh
  exact other_entry_sparesNextId F ⟨ha, hb, hc, hd, notRequest, hh⟩

/-- **Every entry outside the request's row spares every record** (`SparesRecord`), under the hash
premise for the frame's own preimages and the words of the token, whatever the frame's exit. -/
theorem posm_sparesRecord_off_requests : PosmSparesRecordOn (· ∉ rowB2ef) := by
  intro F notRequest
  by_cases ha : entrySelector F ∈ rowB2a
  · exact approval_entries_sparesRecord F ha
  by_cases hb : entrySelector F ∈ rowB2b
  · exact permit_entries_sparesRecord F hb
  by_cases hc : entrySelector F ∈ rowB2c
  · exact transfer_entries_sparesRecord F hc
  by_cases hd : entrySelector F ∈ rowB2d
  · exact subscribe_entries_sparesRecord F hd
  by_cases hh : entrySelector F ∈ rowB2h
  · exact multicall_sparesRecord F hh
  exact other_entry_sparesRecord F ⟨ha, hb, hc, hd, notRequest, hh⟩

/-- The selectors of the two request shells, which take and clear the lock. -/
def shellSelectors : List Nat := [selModifyLiquidities, selModifyLiquiditiesWithoutUnlock]

/-- **A frame of the position manager not entered by a shell writes no transient word.** -/
theorem posm_noTStore_of_not_shell {F : Frame.Run.Node} (frame : PosmFrame F)
    (notShell : entrySelector F ∉ shellSelectors) : NoTStore F := by
  by_cases callback : entrySelector F = selCallbackEntry
  · exact callback_noTStore callback frame
  · refine (posm_quiet_off_requests F ?_ frame).1
    simp only [rowB2ef, shellSelectors, List.mem_cons, List.not_mem_nil, or_false] at notShell ⊢
    rintro (h | h | h)
    · exact notShell (.inl h)
    · exact notShell (.inr h)
    · exact callback h

end Blanc.V4.Proof
