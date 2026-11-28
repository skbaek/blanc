import Jaune.Memory

/-!
# Memory bytes, pointwise

Generic facts about Jaune's `Memory` read pointwise: the byte at a position (`Memory.byteAt`,
zero past the backed data) after a write (`byteAt_write`), and a read as the list of bytes at its
positions (`read_fst`). Written for the PoolManager's creation walk (goal `blanc-uniswap-line-v1`);
contract-neutral. These facts are restated here and duplicate the walk kit's
`Blanc/Lift/MemFacts.lean` (present since the merge), pending the other host's hoist.
-/

namespace Blanc.Lift

open Jaune

/-- The byte at position `k` of memory (zero past the backed data). -/
def byteAt (m : Memory) (k : Nat) : UInt8 := m.data.getD k 0

theorem array_getD_set {a : Array UInt8} {i : Nat} {y : UInt8} (h : i < a.size) (k : Nat) :
    (a.set i y h).getD k 0 = if k = i then y else a.getD k 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_set]
  by_cases hk : k = i
  · subst hk; simp only [↓reduceIte, Option.getD_some]
  · simp only [Ne.symm hk, ↓reduceIte, hk]

theorem array_getD_writeIfInBounds :
    ∀ (ys : List UInt8) (a : Array UInt8) (n k : Nat),
      (Array.writeIfInBounds a n ys).getD k 0 =
        if n ≤ k ∧ k < n + ys.length ∧ k < a.size then ys.getD (k - n) 0 else a.getD k 0 := by
  intro ys
  induction ys with
  | nil =>
    intro a n k
    have : ¬ (n ≤ k ∧ k < n + 0 ∧ k < a.size) := by omega
    simp only [List.length_nil, this, ↓reduceIte]
    rfl
  | cons y ys ih =>
    intro a n k
    by_cases hn : n < a.size
    · rw [Array.writeIfInBounds, dite_eq_left hn, ih, Array.size_set, array_getD_set hn]
      by_cases hk : k = n
      · subst hk
        have h1 : ¬ (k + 1 ≤ k) := by omega
        have h2 : k ≤ k ∧ k < k + (y :: ys).length ∧ k < a.size := by simp only [List.length_cons]; omega
        rw [if_neg (by omega), if_pos h2, Nat.sub_self, if_pos rfl]
        rfl
      · by_cases hr : n + 1 ≤ k ∧ k < n + 1 + ys.length ∧ k < a.size
        · have h2 : n ≤ k ∧ k < n + (y :: ys).length ∧ k < a.size := by simp only [List.length_cons]; omega
          rw [if_pos hr, if_pos h2]
          obtain ⟨j, rfl⟩ : ∃ j, k = n + 1 + j := ⟨k - (n + 1), by omega⟩
          rw [show n + 1 + j - n = j + 1 by omega, show n + 1 + j - (n + 1) = j by omega]
          rfl
        · have h2 : ¬ (n ≤ k ∧ k < n + (y :: ys).length ∧ k < a.size) := by
            simp only [List.length_cons]; omega
          rw [if_neg hr, if_neg h2, if_neg hk]
    · rw [Array.writeIfInBounds, dite_eq_right hn]
      have h2 : ¬ (n ≤ k ∧ k < n + (y :: ys).length ∧ k < a.size) := by omega
      rw [if_neg h2]

theorem array_getD_copyIfInBounds (xs ys : Array UInt8) (k : Nat) :
    (Array.copyIfInBounds xs ys).getD k 0 =
      if k < xs.size ∧ k < ys.size then xs.getD k 0 else ys.getD k 0 := by
  have key : ∀ (l : List UInt8) (a : Array UInt8) (n : Nat),
      (List.foldl (fun (ysn : Array UInt8 × Nat) x => (ysn.fst.setIfInBounds ysn.snd x, ysn.snd + 1))
        (a, n) l).fst.getD k 0 =
        if n ≤ k ∧ k < n + l.length ∧ k < a.size then l.getD (k - n) 0 else a.getD k 0 := by
    intro l
    induction l with
    | nil =>
      intro a n
      have : ¬ (n ≤ k ∧ k < n + ([] : List UInt8).length ∧ k < a.size) := by
        simp only [List.length_nil]; omega
      rw [if_neg this]; rfl
    | cons x l ih =>
      intro a n
      rw [List.foldl_cons, ih, Array.size_setIfInBounds]
      have hset : (a.setIfInBounds n x).getD k 0 = if k = n ∧ n < a.size then x else a.getD k 0 := by
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
        by_cases hk : k = n
        · subst hk
          by_cases ha : k < a.size <;> simp only [↓reduceIte, ha, Option.getD_some, and_self, Option.getD_none, and_false, not_false_eq_true, getElem?_neg]
        · simp only [Ne.symm hk, ↓reduceIte, hk, false_and]
      rw [hset]
      by_cases hk : k = n
      · subst hk
        have h1 : ¬ (k + 1 ≤ k) := by omega
        by_cases ha : k < a.size
        · simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, ha, and_true,
            false_and, ↓reduceIte, and_self, Std.le_refl, List.length_cons, lt_add_iff_pos_right,
            add_pos_iff, zero_lt_one, or_true, tsub_self, List.getD_eq_getElem?_getD, getElem?_pos,
            List.getElem_cons_zero, Option.getD_some]
        · simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, ha, and_false,
            and_self, ↓reduceIte, Array.getD_eq_getD_getElem?, not_false_eq_true, getElem?_neg,
            Option.getD_none, Std.le_refl, List.length_cons, lt_add_iff_pos_right, add_pos_iff,
            zero_lt_one, or_true]
      · by_cases hr : n + 1 ≤ k ∧ k < n + 1 + l.length ∧ k < a.size
        · have h2 : n ≤ k ∧ k < n + (x :: l).length ∧ k < a.size := by simp only [List.length_cons]; omega
          rw [if_pos hr, if_pos h2]
          obtain ⟨j, rfl⟩ : ∃ j, k = n + 1 + j := ⟨k - (n + 1), by omega⟩
          rw [show n + 1 + j - n = j + 1 by omega, show n + 1 + j - (n + 1) = j by omega]
          rfl
        · have h2 : ¬ (n ≤ k ∧ k < n + (x :: l).length ∧ k < a.size) := by
            simp only [List.length_cons]; omega
          rw [if_neg hr, if_neg h2]
          simp only [hk, false_and, ↓reduceIte, Array.getD_eq_getD_getElem?]
  unfold Array.copyIfInBounds
  dsimp only
  rw [← Array.foldl_toList, key]
  simp only [Nat.zero_le, true_and, Nat.zero_add, Array.length_toList, Nat.sub_zero]
  by_cases h : k < xs.size ∧ k < ys.size
  · rw [if_pos h, if_pos h]
    simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  · rw [if_neg h, if_neg h]

/-- **A write, pointwise**: the written window holds the bytes, every other position its byte
before. -/
theorem Memory.byteAt_write (m : Memory) (i : Nat) (bs : Bytes) (k : Nat) :
    byteAt (m.write i bs) k =
      if i ≤ k ∧ k < i + bs.length then bs.getD (k - i) 0 else byteAt m k := by
  have hwf := m.wf
  cases bs with
  | nil =>
    have : ¬ (i ≤ k ∧ k < i + 0) := by omega
    simp only [Memory.write, List.length_nil, this, ↓reduceIte]
  | cons b bs' =>
    unfold Memory.write
    dsimp only
    split
    · split
      · rename_i h1 h2
        simp only [byteAt]
        rw [array_getD_writeIfInBounds]
        by_cases hk : i ≤ k ∧ k < i + (b :: bs').length
        · rw [if_pos ⟨hk.1, hk.2, by omega⟩, if_pos hk]
        · rw [if_neg (by tauto), if_neg hk]
      · rename_i h1 h2
        simp only [byteAt]
        rw [array_getD_writeIfInBounds, array_getD_copyIfInBounds]
        simp only [Array.size_copyIfInBounds, Array.size_replicate]
        by_cases hk : i ≤ k ∧ k < i + (b :: bs').length
        · rw [if_pos ⟨hk.1, hk.2, hk.2⟩, if_pos hk]
        · rw [if_neg (by tauto), if_neg hk]
          by_cases hd : k < m.data.size
          · rw [if_pos ⟨hd, by omega⟩]
          · rw [if_neg (by tauto)]
            simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
            rw [Array.getElem?_eq_none (by omega)]
            split <;> rfl
    · rename_i h1
      simp only [byteAt]
      rw [array_getD_writeIfInBounds, array_getD_copyIfInBounds]
      simp only [Array.size_copyIfInBounds, Array.size_replicate]
      have hc : i + (b :: bs').length ≤ ceil32 (i + (b :: bs').length) := by
        unfold ceil32; split <;> omega
      by_cases hk : i ≤ k ∧ k < i + (b :: bs').length
      · rw [if_pos ⟨hk.1, hk.2, by omega⟩, if_pos hk]
      · rw [if_neg (by tauto), if_neg hk]
        by_cases hd : k < m.data.size
        · rw [if_pos ⟨hd, by omega⟩]
        · rw [if_neg (by tauto)]
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
          rw [Array.getElem?_eq_none (by omega)]
          split <;> rfl

theorem array_sliceD_go {a : Array UInt8} :
    ∀ (n m : Nat) (acc : List UInt8),
      Array.sliceD.go a acc m n 0 = (List.range n).map (fun t => a.getD (m + t) 0) ++ acc := by
  intro n
  induction n with
  | zero => intro m acc; rfl
  | succ n ih =>
    intro m acc
    rw [Array.sliceD.go, ih, List.range_succ, List.map_append, List.append_assoc]
    rfl

/-- **A read, pointwise**: the bytes at its positions. -/
theorem Memory.read_fst (m : Memory) (i n : Nat) :
    (m.read i n).1 = (List.range n).map (fun t => byteAt m (i + t)) := by
  simp only [Memory.read, Array.sliceD, array_sliceD_go, List.append_nil, byteAt]

theorem Memory.read_snd_data (m : Memory) (i n : Nat) : (m.read i n).2.data = m.data := rfl

theorem Memory.extend_data (m : Memory) (i n : Nat) : (m.extend i n).data = m.data := rfl

end Blanc.Lift
