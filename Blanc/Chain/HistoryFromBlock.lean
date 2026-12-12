import Blanc.Chain.HistoryBlockContext

/-! # A history starting at a selected block of a longer history -/

namespace Blanc.Chain

open Jaune

/-- The first selected run determines the start of the suffix. -/
theorem linked_from_block {cfg : ChainConfig} {start now : BlockChain}
    {runs : List (Block.Run cfg)} (linked : IsHistory cfg start runs now)
    (i : Nat) (inside : i < runs.length) :
    IsHistory cfg runs[i].parent (runs.drop i) now := by
  induction linked with
  | refl => cases inside
  | @step prior last _ ih =>
    have bound : i ≤ prior.length := by
      have h := inside
      rw [List.length_append, List.length_singleton] at h
      omega
    rw [List.drop_append_of_le_length bound]
    by_cases h : i < prior.length
    · rw [List.getElem_append_left h]
      exact .step (ih h)
    have eq : i = prior.length := by omega
    subst i
    rw [List.getElem_concat_length rfl, List.drop_length]
    exact .step .refl

/-- Retain the selected block itself, every later run and the same tip. -/
def fromBlock (hist : History) (i : Nat) (inside : i < hist.runs.length) : History :=
  ⟨hist.cfg, hist.runs[i].parent, hist.runs.drop i, hist.now,
    linked_from_block hist.isHistory i inside⟩

theorem fromBlock_first (hist : History) (i : Nat) (inside : i < hist.runs.length) :
    (fromBlock hist i inside).runs[0]? = some hist.runs[i] := by
  have first : (hist.runs.drop i)[0]? = some hist.runs[i] := by
    rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem inside]
  exact first

theorem fromBlock_time (hist : History) (i : Nat) (inside : i < hist.runs.length) :
    ∀ r ∈ (fromBlock hist i inside).runs,
      hist.runs[i].block.header.timestamp ≤ r.block.header.timestamp := by
  dsimp only [fromBlock]
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
  rw [List.getElem_drop]
  exact timestamp_le_of_index hist (Nat.le_add_right i k) (by rw [List.length_drop] at hk; omega)

end Blanc.Chain
