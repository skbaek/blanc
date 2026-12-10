import Blanc.Lift.WordBits

/-!
# Telling words apart

Small facts for proofs that read a storage word back through writes to other words: adding to a
word is injective in the amount added, so the words at different offsets from one base differ; and
the entries of a duplicate-free list differ pairwise, so one `Nodup` premise over the words a proof
touches yields every inequality it needs, by position.
-/

namespace Blanc.V4

open Jaune Blanc.Lift

/-! ### Offsets from one word -/

/-- Adding to a word is injective in the amount added. -/
theorem word_add_left_cancel {x a b : U256} (h : x + a = x + b) : a = b := by
  apply U256.toNat_inj
  have h' := congrArg U256.toNat h
  rw [WordBits.toNat_add_lt, WordBits.toNat_add_lt] at h'
  have hx := U256.toNat_lt x
  have ha := U256.toNat_lt a
  have hb := U256.toNat_lt b
  omega

/-- A word is not the word a nonzero amount further on. -/
theorem word_ne_add (x : U256) {j : U256} (hj : j ≠ 0) : x ≠ x + j := by
  intro h
  have h0 : x + 0 = x + j := by rw [U256.add_zero]; exact h
  exact hj (word_add_left_cancel h0).symm

/-! ### Entries of a list -/

/-- Two entries of a duplicate-free list at different places differ. -/
theorem ne_of_nodup {α : Type} {l : List α} (h : l.Nodup) (i j : Nat) {a b : α}
    (hi : l[i]? = some a) (hj : l[j]? = some b) (hij : i ≠ j) : a ≠ b := by
  intro e
  obtain ⟨hi', ea⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', eb⟩ := List.getElem?_eq_some_iff.mp hj
  exact hij ((h.getElem_inj_iff).mp (ea.trans (e.trans eb.symm)))

/-- An entry of a list differs from anything not in it. -/
theorem ne_of_not_mem {α : Type} {l : List α} {b : α} (h : b ∉ l) (i : Nat) {a : α}
    (hi : l[i]? = some a) : a ≠ b := fun e => h (e ▸ List.mem_of_getElem? hi)

end Blanc.V4
