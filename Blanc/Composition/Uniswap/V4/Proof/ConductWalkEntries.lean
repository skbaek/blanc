import Blanc.Composition.Uniswap.V4.Proof.ConductInterface
import Blanc.Composition.Uniswap.V4.Proof.IntegrityApprovalEntries
import Blanc.Composition.Uniswap.V4.Proof.IntegrityTransfers
import Blanc.Composition.Uniswap.V4.Proof.IntegritySubscribe

/-! # W1: the ERC-721 entries name the token they store

Goal `blanc-uniswap-line-v1`, section 8. Proves `PosmTokenEntriesName`
(`Proof/ConductInterface.lean`) from the rows' naming lemmas: `approval_entries_name` (row B2a),
`transfer_entries_name` (row B2c) and `subscribe_entries_name` (row B2d). Each walk carries the
token whose word it stores from the call data word it loads it from; hash separation then makes
that token `t`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline

/-- The four token words of `StoresTokenWord`, by base. -/
private theorem storesTokenWord_base {F w : Frame.Run.Node} {t : U256} (store : StoresTokenWord F w t) :
    ∃ b ∈ [Posm.ownerOfBase, Posm.approvedBase, Posm.subscriberBase, Posm.infoBase],
      StoreTo F w (tokenSlot t b) := by
  rcases store with h | h | h | h
  · exact ⟨_, List.mem_cons_self, h⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), h⟩

/-- **W1** (`PosmTokenEntriesName`): the ERC-721 entries name the token they store, and
`setApprovalForAll` with its flag clear makes nobody an operator. -/
theorem posm_token_entries_name : PosmTokenEntriesName := by
  intro F frame _static _sized ref t a apart
  refine ⟨fun member w store => ?_, fun selected w store => ?_⟩
  · obtain ⟨b, which, store⟩ := storesTokenWord_base store
    rcases List.mem_append.mp member with member | member
    · rcases List.mem_append.mp member with member | member
      · obtain ⟨selected, named⟩ := (approval_entries_name member frame apart).1 w b which store
        exact Or.inl ⟨selected, named⟩
      · have named := transfer_entries_name member frame apart w b which store
        have sel : entrySelector F ∈ transferSelectors := member
        simp only [transferSelectors, List.mem_cons, List.not_mem_nil, or_false] at sel
        exact Or.inr (Or.inl ⟨sel, named⟩)
    · have named := subscribe_entries_name member frame apart w b which store
      have sel := member
      simp only [rowB2d, List.mem_cons, List.not_mem_nil, or_false] at sel
      exact Or.inr (Or.inr (Or.inl ⟨sel, named⟩))
  · have member : entrySelector F ∈ rowB2a := by
      rw [selected]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    by_cases zero : calldataWord F.start.context.calldata 1 = 0
    · exact Or.inl ((approval_entries_name member frame apart).2 w store zero)
    · exact Or.inr ⟨selected, zero⟩

end Blanc.V4.Proof
