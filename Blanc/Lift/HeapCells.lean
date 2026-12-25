import Blanc.Lift.MemFacts

/-!
# Structs and arrays in the memory of a Solidity program

A program compiled by `solc` keeps its structs and arrays in memory between `0x80` and the free
pointer, each as some words in a row (`Cells`). `Heap` says of two kinds of blocks that they are
there. Those in `own` are the ones that the program writes to in place. They are apart from
everything else. Those in `fixed` are never written to again, and they may share memory with one
another. An empty array may be at `0x60`, where the word is always 0.

`Heap.step` gives `Heap` again after anything that the program may do: it writes to some blocks in
place, puts others at new places above the free pointer, and adds fixed ones.
-/

namespace Blanc.Lift

open Jaune

/-- Some words in a row, at an address. -/
@[ext] structure Cells where
  start : U256
  words : List U256

namespace Cells

/-- The address after the last word. -/
def stop (b : Cells) : Nat := b.start.toNat + 32 * b.words.length

/-- The memory has these words. -/
def In (b : Cells) (m : Memory) : Prop :=
  ∀ i word, b.words[i]? = some word → m.wordAt (b.start.toNat + 32 * i) = word

/-- The two have no byte in common. -/
def Apart (a b : Cells) : Prop := a.stop ≤ b.start.toNat ∨ b.stop ≤ a.start.toNat

theorem Apart.symm {a b : Cells} (h : a.Apart b) : b.Apart a := Or.symm h

/-- The block was allocated while the free pointer went from `fp` to `fp'`. -/
structure Fresh (b : Cells) (fp fp' : U256) : Prop where
  low : fp.toNat ≤ b.start.toNat
  high : b.stop ≤ fp'.toNat

theorem In.keep {b : Cells} {m m' : Memory} (h : b.In m)
    (same : ∀ j, b.start.toNat ≤ j → j < b.stop → m'.byteAt j = m.byteAt j) : b.In m' := by
  intro i word at_
  obtain ⟨small, -⟩ := List.getElem?_eq_some_iff.mp at_
  rw [← h i word at_]
  refine Memory.wordAt_eq_of_agreeOn fun j low high => same j (by omega) ?_
  unfold stop
  omega

theorem in_nil {start : U256} {m : Memory} : In ⟨start, []⟩ m := fun _ _ h => by cases h

theorem in_cons {start : U256} {m : Memory} {word : U256} {words : List U256}
    (first : m.wordAt start.toNat = word)
    (rest : ∀ i word, words[i]? = some word → m.wordAt (start.toNat + 32 * (i + 1)) = word) :
    In ⟨start, word :: words⟩ m := by
  rintro (_ | i) x at_
  · cases at_
    exact first
  · exact rest i x at_

end Cells

/-- What the memory holds, up to the free pointer `fp`. -/
structure Heap {ι : Type} (m : Memory) (fp : U256) (own : ι → Cells) (fixed : List Cells) : Prop where
  free : m.wordAt 0x40 = fp
  bottom : 0x80 ≤ fp.toNat
  own_in : ∀ i, (own i).In m
  own_low : ∀ i, 0x80 ≤ (own i).start.toNat
  own_high : ∀ i, (own i).stop ≤ fp.toNat
  own_apart : ∀ i j, i ≠ j → (own i).Apart (own j)
  fixed_in : ∀ b ∈ fixed, b.In m
  fixed_low : ∀ b ∈ fixed, 0x60 ≤ b.start.toNat
  fixed_high : ∀ b ∈ fixed, b.stop ≤ fp.toNat
  fixed_apart : ∀ b ∈ fixed, ∀ i, b.Apart (own i)

namespace Heap

variable {ι : Type} {m m' : Memory} {fp fp' : U256} {own own' : ι → Cells}
  {fixed fixed' : List Cells}

/-- A word of a block that is written to in place. -/
theorem word (h : Heap m fp own fixed) (i : ι) (n : Nat) {w : U256}
    (is : (own i).words[n]? = some w) : m.wordAt ((own i).start.toNat + 32 * n) = w :=
  h.own_in i n w is

/-- A word of a fixed block. -/
theorem fixed_word (h : Heap m fp own fixed) {b : Cells} (member : b ∈ fixed) (n : Nat) {w : U256}
    (is : b.words[n]? = some w) : m.wordAt (b.start.toNat + 32 * n) = w :=
  h.fixed_in b member n w is

/-- Fixed blocks can be forgotten. -/
theorem forget (h : Heap m fp own fixed) (le : fixed' ⊆ fixed) : Heap m fp own fixed' :=
  { h with
    fixed_in := fun b member => h.fixed_in b (le member)
    fixed_low := fun b member => h.fixed_low b (le member)
    fixed_high := fun b member => h.fixed_high b (le member)
    fixed_apart := fun b member => h.fixed_apart b (le member) }

/-- The blocks in `changed` are written to in place or are somewhere new, the others are as they
were, and all blocks that are new among the fixed ones were allocated now. -/
theorem step (h : Heap m fp own fixed) (changed : List ι)
    (free : m'.wordAt 0x40 = fp') (le : fp.toNat ≤ fp'.toNat)
    (kept : ∀ j, 0x60 ≤ j → j < fp.toNat →
      (∀ i ∈ changed, j < (own i).start.toNat ∨ (own i).stop ≤ j) → m'.byteAt j = m.byteAt j)
    (rest : ∀ i, i ∉ changed → own' i = own i)
    (now : ∀ i ∈ changed, (own' i).In m' ∧
      (((own' i).start = (own i).start ∧ (own' i).words.length = (own i).words.length) ∨
        (own' i).Fresh fp fp'))
    (apart : ∀ i ∈ changed, ∀ j ∈ changed, i ≠ j → (own' i).Fresh fp fp' → (own' j).Fresh fp fp' →
      (own' i).Apart (own' j))
    (news : ∀ b ∈ fixed', b ∈ fixed ∨ b.In m' ∧ b.Fresh fp fp' ∧
      ∀ i ∈ changed, (own' i).Fresh fp fp' → b.Apart (own' i)) :
    Heap m' fp' own' fixed' := by
  have place : ∀ i, ((own' i).start = (own i).start ∧ (own' i).stop = (own i).stop) ∨
      i ∈ changed ∧ (own' i).Fresh fp fp' := by
    intro i
    by_cases member : i ∈ changed
    · rcases (now i member).2 with ⟨start, length⟩ | fresh
      · exact .inl ⟨start, by unfold Cells.stop; rw [start, length]⟩
      · exact .inr ⟨member, fresh⟩
    · rw [rest i member]
      exact .inl ⟨rfl, rfl⟩
  have bottom := h.bottom
  have out {i i' : ι} {j : Nat} (apart : (own i).Apart (own i')) (low : (own i).start.toNat ≤ j)
      (high : j < (own i).stop) : j < (own i').start.toNat ∨ (own i').stop ≤ j := by
    unfold Cells.Apart at apart
    omega
  have own_low : ∀ i, 0x80 ≤ (own' i).start.toNat := fun i => by
    rcases place i with ⟨start, -⟩ | ⟨-, fresh⟩
    · rw [start]
      exact h.own_low i
    · exact bottom.trans fresh.low
  have own_high : ∀ i, (own' i).stop ≤ fp'.toNat := fun i => by
    rcases place i with ⟨-, stop⟩ | ⟨-, fresh⟩
    · rw [stop]
      exact (h.own_high i).trans le
    · exact fresh.high
  have own_in : ∀ i, (own' i).In m' := fun i => by
    by_cases member : i ∈ changed
    · exact (now i member).1
    · rw [rest i member]
      have below := h.own_low i
      have above := h.own_high i
      exact (h.own_in i).keep fun j low high => kept j (by omega) (by omega) fun i' member' =>
        out (h.own_apart i i' fun same => member (same ▸ member')) low high
  have own_apart : ∀ i j, i ≠ j → (own' i).Apart (own' j) := fun i j ne => by
    have before := h.own_apart i j ne
    have hi := h.own_high i
    have hj := h.own_high j
    unfold Cells.Apart at before ⊢
    rcases place i with ⟨start, stop⟩ | ⟨mi, fi⟩ <;> rcases place j with ⟨start', stop'⟩ | ⟨mj, fj⟩
    · rw [start, stop, start', stop']
      exact before
    · have low := fj.low
      rw [start, stop]
      omega
    · have low := fi.low
      rw [start', stop']
      omega
    · exact apart i mi j mj ne fi fj
  refine ⟨free, bottom.trans le, own_in, own_low, own_high, own_apart, fun b member => ?_,
    fun b member => ?_, fun b member => ?_, fun b member i => ?_⟩ <;>
    rcases news b member with old | ⟨is, fresh, others⟩
  · have below := h.fixed_low b old
    have above := h.fixed_high b old
    refine (h.fixed_in b old).keep fun j low high => kept j (by omega) (by omega) fun i' member' => ?_
    have before := h.fixed_apart b old i'
    unfold Cells.Apart at before
    omega
  · exact is
  · exact h.fixed_low b old
  · have low := fresh.low
    omega
  · exact (h.fixed_high b old).trans le
  · exact fresh.high
  · have before := h.fixed_apart b old i
    have above := h.fixed_high b old
    unfold Cells.Apart at before ⊢
    rcases place i with ⟨start, stop⟩ | ⟨mi, fi⟩
    · rw [start, stop]
      exact before
    · have low := fi.low
      omega
  · rcases place i with ⟨start, stop⟩ | ⟨mi, fi⟩
    · have low := fresh.low
      have above := h.own_high i
      unfold Cells.Apart
      rw [start, stop]
      omega
    · exact others i mi fi

/-- Nothing below the free pointer was written to. Fixed blocks may be new. -/
theorem grow (h : Heap m fp own fixed) (free : m'.wordAt 0x40 = fp') (le : fp.toNat ≤ fp'.toNat)
    (kept : m'.AgreeOn 0x60 fp.toNat m)
    (news : ∀ b ∈ fixed', b ∈ fixed ∨ b.In m' ∧ b.Fresh fp fp') : Heap m' fp' own fixed' :=
  h.step [] free le (fun j low high _ => kept j low high) (fun _ _ => rfl)
    (fun _ member => (List.not_mem_nil member).elim) (fun _ member => (List.not_mem_nil member).elim)
    fun b member => (news b member).imp_right fun new =>
      ⟨new.1, new.2, fun _ member => (List.not_mem_nil member).elim⟩

/-- One block was written to in place. -/
theorem write (h : Heap m fp own fixed) (i : ι)
    (free : m'.wordAt 0x40 = fp') (le : fp.toNat ≤ fp'.toNat)
    (kept : ∀ j, 0x60 ≤ j → j < fp.toNat → j < (own i).start.toNat ∨ (own i).stop ≤ j →
      m'.byteAt j = m.byteAt j)
    (rest : ∀ j, j ≠ i → own' j = own j)
    (now : (own' i).In m') (start : (own' i).start = (own i).start)
    (length : (own' i).words.length = (own i).words.length)
    (news : ∀ b ∈ fixed', b ∈ fixed ∨ b.In m' ∧ b.Fresh fp fp') : Heap m' fp' own' fixed' := by
  have same : (own' i).stop ≤ fp.toNat := by
    have := h.own_high i
    unfold Cells.stop at this ⊢
    rwa [start, length]
  refine h.step [i] free le (fun j low high out => kept j low high (out i List.mem_cons_self))
    (fun j other => rest j fun is => other (is ▸ List.mem_cons_self)) ?_ ?_ ?_
  · intro j member
    cases List.mem_singleton.mp member
    exact ⟨now, .inl ⟨start, length⟩⟩
  · intro j member k member'
    cases List.mem_singleton.mp member
    cases List.mem_singleton.mp member'
    exact fun ne => (ne rfl).elim
  · refine fun b member => (news b member).imp_right fun new => ⟨new.1, new.2, fun j member => ?_⟩
    cases List.mem_singleton.mp member
    exact fun _ => .inr (same.trans new.2.low)

/-- A single `MSTORE` changes just the named field, leaving the other blocks in place. -/
theorem store (h : Heap m fp own fixed) (i : ι) (k : Nat) (value : U256)
    (inside : k < (own i).words.length) (rest : ∀ j, j ≠ i → own' j = own j)
    (start : (own' i).start = (own i).start)
    (words : (own' i).words = (own i).words.set k value) :
    Heap (m.write ((own i).start.toNat + 32 * k) value.toBytes) fp own' fixed := by
  have low := h.own_low i
  have size := U256.length_toBytes value
  refine h.write i ?_ (Nat.le_refl _) ?_ rest ?_ start
    (by rw [words, List.length_set]) fun _ member => .inl member
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega))]
    exact h.free
  · intro j _ _ out
    unfold Cells.stop at out
    rcases out with before | after
    · exact Memory.byteAt_write_of_lt (by omega)
    · exact Memory.byteAt_write_of_ge (by omega)
  · intro n w at_
    rw [start]
    rw [words] at at_
    by_cases same : k = n
    · subst n
      rw [List.getElem?_set_self inside] at at_
      cases at_
      exact Memory.wordAt_write_self _ _ _
    · rw [List.getElem?_set_ne same] at at_
      rw [Memory.wordAt_write_disjoint _ _ _ _ (by omega)]
      exact h.word i n at_

end Heap

end Blanc.Lift
