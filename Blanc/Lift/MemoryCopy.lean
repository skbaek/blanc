import Blanc.Lift.MemFacts

/-!
# Memory after an `MCOPY`

`Memory.copyWithin m d s n` is the memory an `MCOPY` leaves: the `n` bytes at `s`, all read before
any is written, now stand at `d`. The ranges may overlap in either direction, and every fact here
holds for overlapping ranges, because each reads the source in the memory **before** the copy.

* One byte: `Memory.byteAt_copyWithin`.
* A window `[i, i + k)` against the destination `[d, d + n)`: inside it
  (`Memory.read_copyWithin_inside`, and `Memory.read_copyWithin_self` for all of it), away from it
  (`Memory.read_copyWithin_disjoint`), across its start (`Memory.read_copyWithin_start`), across its
  end (`Memory.read_copyWithin_end`) and around it (`Memory.read_copyWithin_cover`). A window that
  straddles comes back as its pieces, each a window of the memory before the copy.
* One word: `Memory.wordAt_copyWithin_inside`, `Memory.wordAt_copyWithin_disjoint`.
* The size: `Memory.size_copyWithin`. `memorySizeAfterAccesses_move` turns the two ranges an
  `MCOPY` pays for into the one that ends later.
-/

namespace Jaune

/-- The memory after `MCOPY` with destination `d`, source `s` and size `n`. -/
def Memory.copyWithin (m : Memory) (d s n : Nat) : Memory :=
  (m.extend s n).write d (m.read s n).1

/-- A byte of the destination is the source byte before the copy; every other byte is kept. -/
theorem Memory.byteAt_copyWithin (m : Memory) (d s n j : Nat) :
    (m.copyWithin d s n).byteAt j =
      if d ≤ j ∧ j < d + n then m.byteAt (s + (j - d)) else m.byteAt j := by
  unfold Memory.copyWithin
  rw [Memory.byteAt_write, Memory.read_length, Memory.byteAt_extend]
  by_cases h : d ≤ j ∧ j < d + n
  · have hlt : j - d < n := by omega
    simp only [h, and_self, ↓reduceIte]
    rw [Memory.read_eq_map, List.getD, List.getElem?_map, List.getElem?_range hlt,
      Option.map_some, Option.getD_some]
  · simp only [h, ↓reduceIte]

/-- Outside the destination the copy changes nothing. -/
theorem Memory.agreeOn_copyWithin_of_disjoint (m : Memory) (d s n : Nat) {lo hi : Nat}
    (h : d + n ≤ lo ∨ hi ≤ d) : (m.copyWithin d s n).AgreeOn lo hi m := by
  intro j hlo hhi
  have out : ¬ (d ≤ j ∧ j < d + n) := by omega
  rw [Memory.byteAt_copyWithin]
  simp only [out, ↓reduceIte]

/-- **A window inside the destination** holds the matching source window as it was before. -/
theorem Memory.read_copyWithin_inside (m : Memory) (d s n : Nat) {i k : Nat}
    (lo : d ≤ i) (hi : i + k ≤ d + n) :
    ((m.copyWithin d s n).read i k).1 = (m.read (s + (i - d)) k).1 := by
  rw [Memory.read_eq_map, Memory.read_eq_map]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have within : d ≤ i + j ∧ i + j < d + n := by omega
  rw [Memory.byteAt_copyWithin]
  simp only [within, and_self, ↓reduceIte]
  rw [show s + (i + j - d) = s + (i - d) + j by omega]

/-- The whole destination holds the whole source as it was before. -/
theorem Memory.read_copyWithin_self (m : Memory) (d s n : Nat) :
    ((m.copyWithin d s n).read d n).1 = (m.read s n).1 := by
  rw [Memory.read_copyWithin_inside m d s n (Nat.le_refl d) (Nat.le_refl _), Nat.sub_self,
    Nat.add_zero]

/-- **A window away from the destination** is kept. -/
theorem Memory.read_copyWithin_disjoint (m : Memory) (d s n : Nat) {i k : Nat}
    (h : d + n ≤ i ∨ i + k ≤ d) : ((m.copyWithin d s n).read i k).1 = (m.read i k).1 :=
  Memory.read_eq_of_agreeOn (m.agreeOn_copyWithin_of_disjoint d s n h)

/-- **A window across the destination's start**: kept bytes, then the first source bytes. -/
theorem Memory.read_copyWithin_start (m : Memory) (d s n : Nat) {i k : Nat}
    (lo : i ≤ d) (mid : d ≤ i + k) (hi : i + k ≤ d + n) :
    ((m.copyWithin d s n).read i k).1 = (m.read i (d - i)).1 ++ (m.read s (i + k - d)).1 := by
  rw [show k = (d - i) + (i + k - d) by omega, Memory.read_append,
    show i + (d - i) = d by omega,
    Memory.read_copyWithin_disjoint m d s n (.inr (by omega)),
    Memory.read_copyWithin_inside m d s n (Nat.le_refl d) (by omega), Nat.sub_self, Nat.add_zero,
    show i + (d - i + (i + k - d)) - d = i + k - d by omega]

/-- **A window across the destination's end**: the last source bytes, then kept bytes. -/
theorem Memory.read_copyWithin_end (m : Memory) (d s n : Nat) {i k : Nat}
    (lo : d ≤ i) (mid : i ≤ d + n) (hi : d + n ≤ i + k) :
    ((m.copyWithin d s n).read i k).1 =
      (m.read (s + (i - d)) (d + n - i)).1 ++ (m.read (d + n) (i + k - (d + n))).1 := by
  have split := Memory.read_append (m.copyWithin d s n) i (d + n - i) (i + k - (d + n))
  rw [show d + n - i + (i + k - (d + n)) = k by omega, show i + (d + n - i) = d + n by omega,
    Memory.read_copyWithin_inside m d s n (k := d + n - i) lo (by omega),
    Memory.read_copyWithin_disjoint m d s n (i := d + n) (.inl (Nat.le_refl _))] at split
  exact split

/-- **A window around the destination**: kept bytes, the source, kept bytes. -/
theorem Memory.read_copyWithin_cover (m : Memory) (d s n : Nat) {i k : Nat}
    (lo : i ≤ d) (hi : d + n ≤ i + k) :
    ((m.copyWithin d s n).read i k).1 =
      (m.read i (d - i)).1 ++ ((m.read s n).1 ++ (m.read (d + n) (i + k - (d + n))).1) := by
  have split := Memory.read_append (m.copyWithin d s n) i (d - i) (i + k - d)
  rw [show d - i + (i + k - d) = k by omega, show i + (d - i) = d by omega,
    Memory.read_copyWithin_disjoint m d s n (k := d - i) (.inr (by omega)),
    Memory.read_copyWithin_end m d s n (Nat.le_refl d) (by omega) (by omega), Nat.sub_self,
    Nat.add_zero, show d + n - d = n by omega, show d + (i + k - d) = i + k by omega] at split
  exact split

/-- A word inside the destination is the matching source word before the copy. -/
theorem Memory.wordAt_copyWithin_inside (m : Memory) (d s n : Nat) {i : Nat}
    (lo : d ≤ i) (hi : i + 32 ≤ d + n) :
    (m.copyWithin d s n).wordAt i = m.wordAt (s + (i - d)) := by
  unfold Memory.wordAt
  rw [Memory.read_copyWithin_inside m d s n lo hi]

/-- A word away from the destination is kept. -/
theorem Memory.wordAt_copyWithin_disjoint (m : Memory) (d s n : Nat) {i : Nat}
    (h : d + n ≤ i ∨ i + 32 ≤ d) : (m.copyWithin d s n).wordAt i = m.wordAt i :=
  Memory.wordAt_eq_of_agreeOn (m.agreeOn_copyWithin_of_disjoint d s n h)

/-- The two ranges of an `MCOPY` extend the memory as the one that ends later does. -/
theorem memorySizeAfterAccesses_move (size d s n : Nat) :
    memorySizeAfterAccesses size [(s, n), (d, n)] = memorySizeAfterAccess size (max d s) n := by
  simp only [memorySizeAfterAccesses, memorySizeAfterAccess]
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]
  · simp only [hn, ↓reduceIte, ceilDiv, Nat.max_def]
    repeat' split
    all_goals omega

/-- On word-aligned memory, the copy leaves the size the two ranges are charged for. -/
theorem Memory.size_copyWithin {m : Memory} (aligned : 32 ∣ m.size) (d s n : Nat) :
    (m.copyWithin d s n).size = memorySizeAfterAccess m.size (max d s) n := by
  unfold Memory.copyWithin
  rw [MemoryEffect.write_size (MemoryEffect.memorySizeAfterAccess_dvd s n aligned),
    Memory.read_length, ← memorySizeAfterAccesses_move]
  rfl

/-! ### Uses: overlapping copies -/

/-- Moving 64 bytes up by one word, over themselves: the word now at `p + 64` is the word that
stood at `p + 32`, although the copy wrote `p + 32` too. -/
example (m : Memory) (p : Nat) :
    (m.copyWithin (p + 32) p 64).wordAt (p + 64) = m.wordAt (p + 32) := by
  rw [Memory.wordAt_copyWithin_inside m _ _ _ (by omega) (by omega)]
  congr 1
  omega

/-- The same copy keeps the word below its destination, although that word is part of its source. -/
example (m : Memory) (p : Nat) : (m.copyWithin (p + 32) p 64).wordAt p = m.wordAt p :=
  Memory.wordAt_copyWithin_disjoint m _ _ _ (.inr (Nat.le_refl _))

/-- Moving bytes down over themselves leaves the source's own bytes, read before the copy. -/
example (m : Memory) (p n : Nat) : ((m.copyWithin p (p + 1) n).read p n).1 = (m.read (p + 1) n).1 :=
  m.read_copyWithin_self _ _ _

/-- A 36-byte window over a selector and a copied word: the selector is kept. -/
example (m : Memory) (p s : Nat) :
    ((m.copyWithin (p + 4) s 32).read p 36).1 = (m.read p 4).1 ++ (m.read s 32).1 := by
  rw [Memory.read_copyWithin_start m _ _ _ (by omega) (by omega) (by omega),
    show p + 4 - p = 4 by omega, show p + 36 - (p + 4) = 32 by omega]

/-- A window that starts before the copied bytes and ends after them. -/
example (m : Memory) (p s : Nat) :
    ((m.copyWithin (p + 4) s 32).read p 40).1 =
      (m.read p 4).1 ++ ((m.read s 32).1 ++ (m.read (p + 36) 4).1) := by
  rw [Memory.read_copyWithin_cover m _ _ _ (by omega) (by omega),
    show p + 4 - p = 4 by omega, show p + 4 + 32 = p + 36 by omega,
    show p + 40 - (p + 36) = 4 by omega]

/-- Copying within 96 bytes of memory does not grow it. -/
example {m : Memory} (h : m.size = 96) : (m.copyWithin 32 0 64).size = 96 := by
  rw [Memory.size_copyWithin (h ▸ by decide), h]
  decide

end Jaune
