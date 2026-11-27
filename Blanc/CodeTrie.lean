import Jaune.Machine

/-!
# Balanced tries over code bytes

`LTrie` is a complete binary tree over list positions: a lookup costs `O(log n)` kernel steps,
where `code.data.toList[pc]?` (and Jaune's `ByteArray.getOp`, which indexes the byte array)
costs `O(pc)` under kernel evaluation. `CodeTrie` bundles the byte trie of a code with its
equality to the list reads. `LTrie.build` builds a trie in one pass, so a literal trie is
checked against the code once (`LTrie.eq_ofList_of_build`).

**The decoder bridge.** Jaune's decoder reads at most 33 bytes from a position: the opcode, and
up to 32 immediate bytes, zero past the end of code (`ByteArray.getOp`). So the operation at
`pc` is the operation at `0` of the 33-byte window from `pc` (`getOp_codeWindow`), and that
window can be read from the trie (`getOp_windowT`). Past the end of code both read `STOP`: the
window is zero there, and byte `0` is `STOP`.

Migrated from Blanc `main` (`Blanc/CodeTrie.lean`, `Blanc/Lift/CodeTriesBuild.lean`); the
instruction-start trie and `jumpdestOkT` are not carried, because the rebased checker has no
jump-destination half (Jaune's `JumpOp.run` decides a destination when it jumps).
-/

namespace Blanc.Lift

open Jaune

/-- A complete binary tree over list positions: at depth `d + 1` the left subtree holds positions
below `2 ^ d`. -/
inductive LTrie (α : Type) : Type
  | leaf : Option α → LTrie α
  | node : LTrie α → LTrie α → LTrie α
deriving DecidableEq

/-- Build the depth-`d` trie of a list (positions `≥ 2 ^ d` are dropped). -/
def LTrie.ofList {α : Type} : Nat → List α → LTrie α
  | 0, l => .leaf l.head?
  | d + 1, l => .node (LTrie.ofList d (l.take (2 ^ d))) (LTrie.ofList d (l.drop (2 ^ d)))

/-- Lookup at position `i` in a depth-`d` trie. -/
def LTrie.get? {α : Type} : Nat → LTrie α → Nat → Option α
  | 0, .leaf a, i => if i = 0 then a else none
  | d + 1, .node l r, i => if i < 2 ^ d then LTrie.get? d l i else LTrie.get? d r (i - 2 ^ d)
  | _, _, _ => none

theorem LTrie.get?_ofList {α : Type} (d : Nat) (l : List α) (hl : l.length ≤ 2 ^ d) (i : Nat) :
    LTrie.get? d (LTrie.ofList d l) i = l[i]? := by
  induction d generalizing l i with
  | zero =>
    cases l with
    | nil => simp only [ofList, List.head?_nil, get?, ite_self, List.length_nil, Nat.not_lt_zero,
      not_false_eq_true, getElem?_neg]
    | cons x xs =>
      have hxs : xs.length = 0 := by
        simp only [List.length_cons, Nat.pow_zero] at hl
        omega
      have : xs = [] := List.eq_nil_of_length_eq_zero hxs
      subst xs
      cases i <;> simp only [ofList, List.head?_cons, get?, ↓reduceIte, List.length_cons,
        List.length_nil, Nat.zero_add, Nat.zero_lt_one, getElem?_pos,
        List.getElem_cons_zero, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
        Nat.add_lt_iff_lt_sub_right, Nat.sub_self, Nat.not_lt_zero, not_false_eq_true,
        getElem?_neg]
  | succ d ih =>
    simp only [LTrie.ofList, LTrie.get?]
    by_cases hi : i < 2 ^ d
    · rw [ite_eq_left hi, ih (l := l.take (2 ^ d)) (i := i)]
      · simp only [hi, List.getElem?_take_of_lt]
      · rw [List.length_take]
        exact Nat.min_le_left _ _
    · rw [ite_eq_right hi, ih (l := l.drop (2 ^ d)) (i := i - 2 ^ d)]
      · rw [List.getElem?_drop]
        congr 1
        omega
      · simp only [List.length_drop]
        rw [Nat.pow_succ] at hl
        omega

/-- The depth-`d` trie of a list in one left-to-right pass, with the unread rest. -/
def LTrie.build {α : Type} : Nat → List α → LTrie α × List α
  | 0, l => (.leaf l.head?, l.tail)
  | d + 1, l =>
    match LTrie.build d l with
    | (t₁, r₁) =>
      match LTrie.build d r₁ with
      | (t₂, r₂) => (.node t₁ t₂, r₂)

/-- `LTrie.ofList d` reads only the first `2 ^ d` positions. -/
theorem LTrie.ofList_take {α : Type} (d : Nat) (l : List α) :
    LTrie.ofList d (l.take (2 ^ d)) = LTrie.ofList d l := by
  induction d generalizing l with
  | zero => cases l <;> rfl
  | succ d ih =>
    simp only [LTrie.ofList, List.take_take, List.drop_take]
    rw [show min (2 ^ d) (2 ^ (d + 1)) = 2 ^ d by rw [Nat.pow_succ]; omega,
      show 2 ^ (d + 1) - 2 ^ d = 2 ^ d by rw [Nat.pow_succ]; omega, ih, ih]

/-- `LTrie.build` is `LTrie.ofList` with the positions past `2 ^ d` as the rest. -/
theorem LTrie.build_eq {α : Type} (d : Nat) (l : List α) :
    LTrie.build d l = (LTrie.ofList d l, l.drop (2 ^ d)) := by
  induction d generalizing l with
  | zero => cases l <;> rfl
  | succ d ih =>
    simp only [LTrie.build, ih, LTrie.ofList, LTrie.ofList_take, List.drop_drop]
    rw [show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by rw [Nat.pow_succ]; omega]

/-- Combining two consecutive `LTrie.build` steps at depth `d` gives depth `d + 1`. -/
theorem LTrie.build_succ_of {α : Type} {d : Nat} {l r₁ r₂ : List α} {t₁ t₂ : LTrie α}
    (h₁ : LTrie.build d l = (t₁, r₁)) (h₂ : LTrie.build d r₁ = (t₂, r₂)) :
    LTrie.build (d + 1) l = (.node t₁ t₂, r₂) := by
  simp only [LTrie.build, h₁, h₂]

/-- A chunk of exact length `2 ^ d` builds identically at the front of `a ++ b`, leaving `b`. -/
theorem LTrie.build_append_exact {α : Type} {d : Nat} {a b : List α} {t : LTrie α}
    (hlen : a.length = 2 ^ d) (ha : LTrie.build d a = (t, [])) :
    LTrie.build d (a ++ b) = (t, b) := by
  rw [LTrie.build_eq] at ha ⊢
  have ht : t = LTrie.ofList d a := (Prod.mk.inj ha).1.symm
  rw [← LTrie.ofList_take, List.take_append, List.take_of_length_le (by omega),
      hlen, Nat.sub_self, List.take_zero, List.append_nil, ← ht,
      List.drop_append, List.drop_of_length_le (by omega),
      hlen, Nat.sub_self, List.drop_zero, List.nil_append]

/-- A trie `LTrie.build` produces is the trie `LTrie.ofList` produces. -/
theorem LTrie.eq_ofList_of_build {α : Type} {d : Nat} {l : List α} {t : LTrie α} {r : List α}
    (h : LTrie.build d l = (t, r)) : t = LTrie.ofList d l := by
  rw [LTrie.build_eq] at h
  exact (Prod.mk.inj h).1.symm

/-- A list `LTrie.build` reads to the end fits in depth `d`. -/
theorem LTrie.length_le_of_build {α : Type} {d : Nat} {l : List α} {t : LTrie α}
    (h : LTrie.build d l = (t, [])) : l.length ≤ 2 ^ d := by
  rw [LTrie.build_eq] at h
  exact List.drop_eq_nil_iff.mp (Prod.mk.inj h).2

/-- The bytes of `code` as a trie of depth `d`, with its equality to the list reads. -/
structure CodeTrie (code : ByteArray) (d : Nat) : Type where
  bytes : LTrie UInt8
  bytes_eq : ∀ i, LTrie.get? d bytes i = code.data.toList[i]?

/-- The code trie from a trie that `LTrie.build` produces from the code's bytes, reading them to
the end: a generated certificate module checks that one equation by kernel evaluation. -/
def CodeTrie.ofBuild (code : ByteArray) (d : Nat) (t : LTrie UInt8)
    (h : LTrie.build d code.data.toList = (t, [])) : CodeTrie code d :=
  { bytes := t
    bytes_eq := fun i => by
      rw [LTrie.eq_ofList_of_build h]
      exact LTrie.get?_ofList d _ (LTrie.length_le_of_build h) i }

/-! ### The decoder reads a 33-byte window -/

/-- `sliceD` with fill byte zero is the list of `byteD` reads. -/
theorem sliceD_eq_map_byteD (xs : ByteArray) (m n : Nat) :
    xs.sliceD m n 0 = (List.range n).map fun i => xs.byteD (m + i) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    unfold ByteArray.sliceD
    by_cases hm : m < xs.size
    · rw [dite_eq_left hm, ih]
      simp only [ByteArray.byteD, hm, ↓reduceDIte, Nat.add_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp]
      rw [show m + 1 + i = m + (i + 1) by omega]
    · rw [dite_eq_right hm]
      simp only [ByteArray.byteD, Nat.add_zero, hm, ↓reduceDIte, List.replicate_succ,
        List.cons.injEq, true_and]
      rw [List.map_congr_left (g := fun _ => (0 : UInt8))]
      · simp only [List.map_const', List.length_range]
      · intro i _
        simp only [Function.comp]
        rw [dite_eq_right (by omega)]

/-- The 33 bytes of `code` from `pc`, zero past its end. -/
def codeWindow (code : ByteArray) (pc : Nat) : ByteArray :=
  ⟨((List.range 33).map fun i => code.byteD (pc + i)).toArray⟩

theorem codeWindow_size (code : ByteArray) (pc : Nat) : (codeWindow code pc).size = 33 := by
  simp only [codeWindow, ByteArray.size, List.size_toArray, List.length_map, List.length_range]

theorem codeWindow_byteD (code : ByteArray) (pc : Nat) {k : Nat} (hk : k < 33) :
    (codeWindow code pc).byteD k = code.byteD (pc + k) := by
  have hs : k < (codeWindow code pc).size := by rw [codeWindow_size]; exact hk
  unfold ByteArray.byteD
  rw [dite_eq_left hs, ByteArray.getElem_eq_getElem_data]
  simp only [codeWindow, List.getElem_toArray, List.getElem_map, List.getElem_range]
  rfl

/-- A longer zero-filled slice begins with the shorter one. -/
theorem sliceD_take (xs : ByteArray) (m n k : Nat) (d : UInt8) :
    (xs.sliceD m (n + k) d).take n = xs.sliceD m n d := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega]
    unfold ByteArray.sliceD
    by_cases hm : m < xs.size
    · rw [dite_eq_left hm, dite_eq_left hm, List.take_succ_cons, ih]
    · rw [dite_eq_right hm, dite_eq_right hm, List.replicate_succ, List.take_succ_cons,
        List.replicate_succ, List.take_replicate]
      congr 1
      rw [Nat.min_eq_left (by omega)]

/-- Jaune's decoder at an in-range position, as a function of the opcode byte, the next byte,
and the 32 bytes after the opcode (`getOp_eq_decodeAt`). -/
def decodeAt (x imm : UInt8) (bs : Bytes) : Option Op :=
  match h : x.toOpClass with
  | .plain =>
    match x, h with
    | 0xE6, _ => some (.next (.dupn imm))
    | 0xE7, _ => some (.next (.swapn imm))
    | 0xE8, _ => some (.next (.exchange imm))
    | _, _ => x.toPlainOp <&> (.next ∘ .plain)
  | .message => x.toMessageOp <&> (.next ∘ .message)
  | .jump => x.toJumpOp <&> .jump
  | .halt => x.toHaltOp <&> .halt
  | .push =>
    some <| .next <| .push (bs.take (x.toNat - 95)) (by
      have := le_of_toOpClass_eq_push x h
      rw [List.length_take]; omega)

theorem getOp_eq_decodeAt {code : ByteArray} {pc : Nat} (hpc : pc < code.size) :
    code.getOp pc = decodeAt code[pc] (code.byteD (pc + 1)) (code.sliceD (pc + 1) 32 0) := by
  unfold ByteArray.getOp decodeAt
  rw [dite_eq_left hpc]
  dsimp only
  congr 1
  funext h
  have hle := le_of_toOpClass_eq_push _ h
  simp only [Option.some.injEq, Op.next.injEq, NextOp.push.injEq]
  have := sliceD_take code (pc + 1) (code[pc].toNat - 95) (32 - (code[pc].toNat - 95)) 0
  rw [show code[pc].toNat - 95 + (32 - (code[pc].toNat - 95)) = 32 by omega] at this
  exact this.symm

/-- In-range positions whose 33-byte windows agree decode equally. -/
theorem getOp_congr {a b : ByteArray} {i j : Nat} (hi : i < a.size) (hj : j < b.size)
    (hr : ∀ k < 33, a.byteD (i + k) = b.byteD (j + k)) : a.getOp i = b.getOp j := by
  have hab : a[i] = b[j] := by
    have h := hr 0 (by omega)
    simpa only [ByteArray.byteD, Nat.add_zero, hi, hj, ↓reduceDIte] using h
  have hs : ∀ n ≤ 32, a.sliceD (i + 1) n 0 = b.sliceD (j + 1) n 0 := by
    intro n hn
    rw [sliceD_eq_map_byteD, sliceD_eq_map_byteD]
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    rw [show i + 1 + k = i + (k + 1) by omega, show j + 1 + k = j + (k + 1) by omega]
    exact hr (k + 1) (by omega)
  have h1 : a.byteD (i + 1) = b.byteD (j + 1) := hr 1 (by omega)
  rw [getOp_eq_decodeAt hi, getOp_eq_decodeAt hj, hab, h1, hs 32 (Nat.le_refl _)]

/-- `getOp` reads only the 33 bytes from `pc`. -/
theorem getOp_codeWindow (code : ByteArray) (pc : Nat) :
    (codeWindow code pc).getOp 0 = code.getOp pc := by
  by_cases hpc : pc < code.size
  · exact getOp_congr (by rw [codeWindow_size]; omega) hpc (fun k hk => by
      rw [Nat.zero_add, codeWindow_byteD code pc hk])
  · have hw : codeWindow code pc = ⟨(List.replicate 33 (0 : UInt8)).toArray⟩ := by
      simp only [codeWindow, ByteArray.mk.injEq]
      congr 1
      rw [List.map_congr_left (g := fun _ => (0 : UInt8))]
      · simp only [List.map_const', List.length_range]
      · intro i _
        simp only [ByteArray.byteD]
        rw [dite_eq_right (by omega)]
    rw [hw]
    unfold ByteArray.getOp
    rw [dite_eq_right hpc]
    rfl

/-- The 33 trie bytes from `pc` (zero past the trie). -/
def windowT (d : Nat) (t : LTrie UInt8) (pc : Nat) : ByteArray :=
  ⟨((List.range 33).map fun i => (LTrie.get? d t (pc + i)).getD 0).toArray⟩

/-- The trie window is the code window. -/
theorem windowT_eq {code : ByteArray} {d : Nat} (T : CodeTrie code d) (pc : Nat) :
    windowT d T.bytes pc = codeWindow code pc := by
  simp only [windowT, codeWindow, ByteArray.mk.injEq, T.bytes_eq]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases h : pc + i < code.size
  · have hl : pc + i < code.data.toList.length := by
      simpa only [Array.length_toList, ByteArray.size_data] using h
    simp only [ByteArray.byteD, h, ↓reduceDIte, List.getElem?_eq_getElem hl, Option.getD_some]
    rfl
  · have hl : ¬ pc + i < code.data.toList.length := by
      simpa only [Array.length_toList, ByteArray.size_data] using h
    simp only [ByteArray.byteD, h, ↓reduceDIte, List.getElem?_eq_none (Nat.le_of_not_gt hl),
      Option.getD_none]

/-- The operation at `pc`, decoded from the trie window: Jaune's `getOp` at `pc`. -/
def getOpT (d : Nat) (t : LTrie UInt8) (pc : Nat) : Option Op :=
  (windowT d t pc).getOp 0

/-- **The decoder bridge.** Reading the operation from the trie window is Jaune's decoder. -/
theorem getOpT_eq {code : ByteArray} {d : Nat} (T : CodeTrie code d) (pc : Nat) :
    getOpT d T.bytes pc = code.getOp pc := by
  rw [getOpT, windowT_eq, getOp_codeWindow]

end Blanc.Lift
