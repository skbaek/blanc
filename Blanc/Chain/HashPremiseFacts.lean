import Blanc.Chain.HashPremise

/-! Separation of a contract's hashed storage words from each other and its plain slots. -/

namespace Blanc.Chain

open Jaune

private def slotShift (i : Nat) : Int := if i < 8 then i else -1

private theorem slotShift_bounds {i : Nat} :
    -1 ≤ slotShift i ∧ slotShift i ≤ 7 := by
  unfold slotShift
  split <;> omega

private theorem slotShift_injective {i j : Nat} (hi : i ∈ slotOffsets) (hj : j ∈ slotOffsets)
    (he : slotShift i = slotShift j) : i = j := by
  simp only [slotOffsets, List.mem_append, List.mem_range, List.mem_singleton] at hi hj
  unfold slotShift at he
  split at he <;> split at he <;> omega

private theorem hashSlot_eq_shift {x : Bytes} (bounds : 1 ≤ keccakN x ∧ keccakN x + 8 ≤ 2 ^ 256)
    {i : Nat} (hi : i ∈ slotOffsets) :
    (hashSlot x i : Int) = (keccakN x : Int) + slotShift i := by
  simp only [slotOffsets, List.mem_append, List.mem_range, List.mem_singleton] at hi
  rcases hi with small | rfl
  · unfold slotShift hashSlot
    have within : keccakN x + i < 2 ^ 256 := by omega
    rw [ite_eq_left small, Nat.mod_eq_of_lt within, Nat.cast_add]
  · unfold slotShift hashSlot
    rw [ite_eq_right (show ¬ (2 ^ 256 - 1 : Nat) < 8 by decide)]
    have offset : keccakN x + (2 ^ 256 - 1) = (keccakN x - 1) + 2 ^ 256 := by omega
    have within : keccakN x - 1 < 2 ^ 256 := by omega
    rw [offset, Nat.add_mod]
    simp only [Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt within]
    omega

/-- Spacing the base hashes by more than eight separates the offsets used by storage
records. The margins at zero and the word limit prevent wraparound. -/
theorem hashSlotsApart_of_spacing {plain : Nat} {all tracked : List Bytes}
    (separated : ∀ x ∈ all, ∀ y ∈ all, x ≠ y →
      8 < max (keccakN x - keccakN y) (keccakN y - keccakN x))
    (clear : ∀ x ∈ all, plain + 1 ≤ keccakN x ∧ keccakN x + 8 ≤ 2 ^ 256)
    (included : ∀ x ∈ tracked, x ∈ all) :
    (∀ x ∈ tracked, ∀ y ∈ tracked, ∀ i ∈ slotOffsets, ∀ j ∈ slotOffsets,
      hashSlot x i = hashSlot y j → x = y ∧ i = j) ∧
      ∀ x ∈ tracked, ∀ i ∈ slotOffsets, ∀ n < plain, hashSlot x i ≠ n := by
  have bounded : ∀ x ∈ all, 1 ≤ keccakN x ∧ keccakN x + 8 ≤ 2 ^ 256 := by
    intro x member
    obtain ⟨lo, hi⟩ := clear x member
    exact ⟨by omega, hi⟩
  constructor
  · intro x hx y hy i hi j hj he
    have eqSlots := congrArg (fun n : Nat => (n : Int)) he
    rw [hashSlot_eq_shift (bounded x (included x hx)) hi,
      hashSlot_eq_shift (bounded y (included y hy)) hj] at eqSlots
    obtain ⟨ilo, ihi⟩ := slotShift_bounds (i := i)
    obtain ⟨jlo, jhi⟩ := slotShift_bounds (i := j)
    have hxy : x = y := by
      by_contra ne
      have far := separated x (included x hx) y (included y hy) ne
      have close : max (keccakN x - keccakN y) (keccakN y - keccakN x) ≤ 8 := by
        apply max_le <;> omega
      omega
    subst y
    exact ⟨rfl, slotShift_injective hi hj (by omega)⟩
  · intro x hx i hi n hn he
    have eqSlots := congrArg (fun m : Nat => (m : Int)) he
    have bounds := bounded x (included x hx)
    rw [hashSlot_eq_shift bounds hi] at eqSlots
    have hshift := slotShift_bounds (i := i)
    have lower := (clear x (included x hx)).1
    omega

end Blanc.Chain
