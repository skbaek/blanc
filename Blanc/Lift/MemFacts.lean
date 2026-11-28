import Jaune.Instructions.MemoryFacts

/-!
# Generic EVM memory byte and word facts

Reusable helpers over Jaune's `Memory` (`Memory.read`, `Memory.write`, `Memory.extend`,
`Memory.extends`): exact byte-level read/write equations, disjointness, agreement-on-range
congruence, 32-byte word reads (`Memory.wordAt`), and byte-packed concatenation lemmas.
-/

namespace Jaune

/-- The byte at logical memory offset `j` (zero outside `m.data`). -/
def Memory.byteAt (m : Memory) (j : Nat) : UInt8 :=
  m.data.getD j 0

/-- The big-endian 32-byte word starting at offset `i`. -/
def Memory.wordAt (m : Memory) (i : Nat) : U256 :=
  Bytes.toU256 (m.read i 32).1

/-- Two memories agree byte-for-byte on `[lo, hi)`. -/
def Memory.AgreeOn (lo hi : Nat) (m₁ m₂ : Memory) : Prop :=
  ∀ j, lo ≤ j → j < hi → m₁.byteAt j = m₂.byteAt j

/-- Two memories agree at every byte offset. -/
def Memory.ByteEq (m₁ m₂ : Memory) : Prop :=
  ∀ j, m₁.byteAt j = m₂.byteAt j

theorem Memory.ByteEq.refl (m : Memory) : m.ByteEq m := fun _ => rfl

theorem Memory.ByteEq.symm {m₁ m₂ : Memory} (h : m₁.ByteEq m₂) : m₂.ByteEq m₁ :=
  fun j => (h j).symm

theorem Memory.ByteEq.trans {m₁ m₂ m₃ : Memory} (h₁ : m₁.ByteEq m₂) (h₂ : m₂.ByteEq m₃) :
    m₁.ByteEq m₃ :=
  fun j => (h₁ j).trans (h₂ j)

theorem Memory.ByteEq.agreeOn {m₁ m₂ : Memory} (h : m₁.ByteEq m₂) (lo hi : Nat) :
    m₁.AgreeOn lo hi m₂ :=
  fun j _ _ => h j

theorem Memory.AgreeOn.mono {lo' hi' lo hi : Nat} {m₁ m₂ : Memory}
    (h : m₁.AgreeOn lo hi m₂) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    m₁.AgreeOn lo' hi' m₂ :=
  fun j hj1 hj2 => h j (Nat.le_trans hlo hj1) (Nat.lt_of_lt_of_le hj2 hhi)

theorem Memory.AgreeOn.symm {lo hi : Nat} {m₁ m₂ : Memory} (h : m₁.AgreeOn lo hi m₂) :
    m₂.AgreeOn lo hi m₁ :=
  fun j h1 h2 => (h j h1 h2).symm

theorem Memory.AgreeOn.trans {lo hi : Nat} {m₁ m₂ m₃ : Memory}
    (h₁ : m₁.AgreeOn lo hi m₂) (h₂ : m₂.AgreeOn lo hi m₃) :
    m₁.AgreeOn lo hi m₃ :=
  fun j h1 h2 => (h₁ j h1 h2).trans (h₂ j h1 h2)

theorem Memory.byteAt_extend (m : Memory) (index size j : Nat) :
    (m.extend index size).byteAt j = m.byteAt j := rfl

theorem Memory.byteAt_extends (m : Memory) (pairs : List (Nat × Nat)) (j : Nat) :
    (m.extends pairs).byteAt j = m.byteAt j := rfl

private theorem le_ceil32 (n : Nat) : n ≤ ceil32 n := by
  simp only [ceil32]
  split <;> omega

private theorem ite_pos' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_neg' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem array_getD_set {α : Type} (xs : Array α) (k j : Nat) (x d : α) (hk : k < xs.size) :
    (xs.set k x hk).getD j d = if j = k then x else xs.getD j d := by
  simp only [Array.getD]
  split
  · rename_i hlt
    have hlt' : j < xs.size := by rw [Array.size_set] at hlt; exact hlt
    by_cases hjk : j = k
    · subst hjk
      rw [ite_pos' rfl]
      exact Array.getElem_set_self hk
    · rw [ite_neg' hjk]
      simp only [hlt', ↓reduceDIte]
      exact Array.getElem_set_ne hk hlt' (Ne.symm hjk)
  · rename_i hlt
    have hnlt : ¬ j < xs.size := by rw [Array.size_set] at hlt; exact hlt
    have hne : j ≠ k := by intro h; subst h; exact hnlt hk
    rw [ite_neg' hne]
    simp only [hnlt, ↓reduceDIte]

private theorem array_getD_setIfInBounds {α : Type} (xs : Array α) (k j : Nat) (x d : α) :
    (xs.setIfInBounds k x).getD j d =
      if k < xs.size ∧ j = k then x else xs.getD j d := by
  unfold Array.setIfInBounds
  split
  · rename_i hk
    rw [array_getD_set xs k j x d hk]
    by_cases hjk : j = k
    · rw [ite_pos' hjk, ite_pos' ⟨hk, hjk⟩]
    · rw [ite_neg' hjk, ite_neg' (fun h => hjk h.2)]
  · rename_i hk
    rw [ite_neg' (fun h => hk h.1)]

private theorem list_foldl_setIfInBounds_getD (l : List UInt8) (ys : Array UInt8) (k j : Nat) :
    (List.foldl (fun (p : Array UInt8 × Nat) x => (p.1.setIfInBounds p.2 x, p.2 + 1))
      (ys, k) l).1.getD j 0 =
      if k ≤ j ∧ j < k + l.length ∧ j < ys.size then l.getD (j - k) 0 else ys.getD j 0 := by
  induction l generalizing ys k with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
    split
    · rename_i h; omega
    · rfl
  | cons x l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (ys.setIfInBounds k x) (k + 1), Array.size_setIfInBounds, array_getD_setIfInBounds]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_neg' (by omega)]
      by_cases hk : j < ys.size
      · rw [ite_pos' ⟨hk, rfl⟩, ite_pos' ⟨Nat.le_refl _, by omega, hk⟩,
          Nat.sub_self, List.getD_cons_zero]
      · rw [ite_neg' (fun h => hk h.1), ite_neg' (fun h => hk h.2.2)]
    · by_cases hmem : k ≤ j ∧ j < k + (l.length + 1) ∧ j < ys.size
      · rw [ite_pos' (by omega), ite_pos' hmem]
        have hm : ∃ m, j - k = m + 1 ∧ j - (k + 1) = m := ⟨j - (k + 1), by omega, rfl⟩
        obtain ⟨m, hm1, hm2⟩ := hm
        rw [hm1, hm2, List.getD_cons_succ]
      · rw [ite_neg' (by omega), ite_neg' (fun hc => hjk hc.2), ite_neg' hmem]

private theorem array_copyIfInBounds_replicate_getD (xs : Array UInt8) (n j : Nat)
    (hle : xs.size ≤ n) :
    (Array.copyIfInBounds xs (Array.replicate n 0)).getD j 0 = xs.getD j 0 := by
  unfold Array.copyIfInBounds
  dsimp only
  rw [← Array.foldl_toList, list_foldl_setIfInBounds_getD]
  simp only [Array.length_toList, Array.size_replicate]
  by_cases hj : j < xs.size
  · rw [ite_pos' ⟨Nat.zero_le _, by omega, Nat.lt_of_lt_of_le hj hle⟩, Nat.sub_zero]
    rw [List.getD, List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hj),
      Option.getD_some, Array.getElem_toList]
    simp only [Array.getD, hj, ↓reduceDIte]
    rfl
  · rw [ite_neg' (by omega)]
    simp only [Array.getD, Array.size_replicate, hj, ↓reduceDIte]
    split
    · exact Array.getElem_replicate _
    · rfl

private theorem array_writeIfInBounds_getD (l : List UInt8) (xs : Array UInt8) (k j : Nat) :
    (Array.writeIfInBounds xs k l).getD j 0 =
      if k ≤ j ∧ j < k + l.length ∧ j < xs.size then l.getD (j - k) 0 else xs.getD j 0 := by
  induction l generalizing xs k with
  | nil =>
    simp only [Array.writeIfInBounds, List.length_nil, Nat.add_zero]
    split
    · rename_i h; omega
    · rfl
  | cons x l ih =>
    simp only [Array.writeIfInBounds, List.length_cons]
    split
    · rename_i hk
      rw [ih (xs.set k x hk) (k + 1)]
      simp only [Array.size_set]
      by_cases hjk : j = k
      · subst hjk
        rw [ite_neg' (by omega), ite_pos' ⟨Nat.le_refl _, by omega, hk⟩,
          array_getD_set xs j j x 0 hk, ite_pos' rfl, Nat.sub_self, List.getD_cons_zero]
      · by_cases hmem : k ≤ j ∧ j < k + (l.length + 1) ∧ j < xs.size
        · rw [ite_pos' (by omega), ite_pos' hmem]
          have hm : ∃ m, j - k = m + 1 ∧ j - (k + 1) = m := ⟨j - (k + 1), by omega, rfl⟩
          obtain ⟨m, hm1, hm2⟩ := hm
          rw [hm1, hm2, List.getD_cons_succ]
        · rw [ite_neg' (by omega), ite_neg' hmem, array_getD_set xs k j x 0 hk, ite_neg' hjk]
    · rename_i hk
      rw [ite_neg' (by omega)]

theorem Memory.byteAt_write (m : Memory) (index : Nat) (bs : Bytes) (j : Nat) :
    (m.write index bs).byteAt j =
      if index ≤ j ∧ j < index + bs.length then bs.getD (j - index) 0 else m.byteAt j := by
  cases bs with
  | nil =>
    simp only [Memory.write, Memory.byteAt, List.length_nil]
    rw [ite_neg' (by omega)]
  | cons b bs' =>
    simp only [Memory.write]
    split
    · rename_i fits
      split
      · rename_i hdata
        simp only [Memory.byteAt]
        rw [array_writeIfInBounds_getD]
        by_cases hmem : index ≤ j ∧ j < index + (b :: bs').length
        · have hj : j < m.data.size := Nat.lt_of_lt_of_le hmem.2 hdata
          rw [ite_pos' ⟨hmem.1, hmem.2, hj⟩, ite_pos' hmem]
        · rw [ite_neg' (fun h => hmem ⟨h.1, h.2.1⟩), ite_neg' hmem]
      · rename_i hdata
        simp only [Memory.byteAt]
        rw [array_writeIfInBounds_getD]
        rw [Array.size_copyIfInBounds, Array.size_replicate]
        rw [array_copyIfInBounds_replicate_getD _ _ _ (by omega)]
        by_cases hmem : index ≤ j ∧ j < index + (b :: bs').length
        · rw [ite_pos' ⟨hmem.1, hmem.2, hmem.2⟩, ite_pos' hmem]
        · rw [ite_neg' (fun h => hmem ⟨h.1, h.2.1⟩), ite_neg' hmem]
    · rename_i fits
      simp only [Memory.byteAt]
      rw [array_writeIfInBounds_getD]
      rw [Array.size_copyIfInBounds, Array.size_replicate]
      have hm_le : m.data.size ≤ ceil32 (index + (b :: bs').length) := by
        have hceil := le_ceil32 (index + (b :: bs').length)
        have hwf := m.wf
        omega
      rw [array_copyIfInBounds_replicate_getD _ _ _ hm_le]
      have hceil : index + (b :: bs').length ≤ ceil32 (index + (b :: bs').length) :=
        le_ceil32 (index + (b :: bs').length)
      by_cases hmem : index ≤ j ∧ j < index + (b :: bs').length
      · rw [ite_pos' ⟨hmem.1, hmem.2, Nat.lt_of_lt_of_le hmem.2 hceil⟩, ite_pos' hmem]
      · rw [ite_neg' (fun h => hmem ⟨h.1, h.2.1⟩), ite_neg' hmem]

theorem Memory.byteAt_write_of_lt {m : Memory} {index : Nat} {bs : Bytes} {j : Nat}
    (h : j < index) : (m.write index bs).byteAt j = m.byteAt j := by
  rw [Memory.byteAt_write]
  rw [ite_neg' (by omega)]

theorem Memory.byteAt_write_of_ge {m : Memory} {index : Nat} {bs : Bytes} {j : Nat}
    (h : index + bs.length ≤ j) : (m.write index bs).byteAt j = m.byteAt j := by
  rw [Memory.byteAt_write]
  rw [ite_neg' (by omega)]

theorem Memory.byteAt_write_in {m : Memory} {index : Nat} {bs : Bytes} {j : Nat}
    (h1 : index ≤ j) (h2 : j < index + bs.length) :
    (m.write index bs).byteAt j = bs.getD (j - index) 0 := by
  rw [Memory.byteAt_write]
  rw [ite_pos' ⟨h1, h2⟩]

theorem Memory.agreeOn_write_of_disjoint (m : Memory) (index lo hi : Nat) (bs : Bytes)
    (hdisj : index + bs.length ≤ lo ∨ hi ≤ index) :
    (m.write index bs).AgreeOn lo hi m := by
  intro j h1 h2
  rcases hdisj with h | h
  · exact Memory.byteAt_write_of_ge (Nat.le_trans h h1)
  · exact Memory.byteAt_write_of_lt (Nat.lt_of_lt_of_le h2 h)

private theorem array_sliceD_go_eq (xs : Array UInt8) (acc : List UInt8) (m n : Nat) (d : UInt8) :
    Array.sliceD.go xs acc m n d =
      (List.range n).map (fun k => xs.getD (m + k) d) ++ acc := by
  induction n generalizing acc with
  | zero =>
    simp only [Array.sliceD.go, List.range_zero, List.map_nil, List.nil_append]
  | succ n ih =>
    rw [Array.sliceD.go, ih, List.range_succ, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append]

theorem Memory.read_eq_map (m : Memory) (i sz : Nat) :
    (m.read i sz).1 = (List.range sz).map (fun k => m.byteAt (i + k)) := by
  simp only [Memory.read, Array.sliceD, array_sliceD_go_eq, List.append_nil, Memory.byteAt]

theorem Memory.read_length (m : Memory) (i sz : Nat) : (m.read i sz).1.length = sz := by
  rw [Memory.read_eq_map, List.length_map, List.length_range]

theorem Memory.read_append (m : Memory) (i a b : Nat) :
    (m.read i (a + b)).1 = (m.read i a).1 ++ (m.read (i + a) b).1 := by
  rw [Memory.read_eq_map, Memory.read_eq_map, Memory.read_eq_map]
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, Nat.add_assoc]

theorem Memory.read_eq_of_agreeOn {m₁ m₂ : Memory} {i sz : Nat}
    (h : m₁.AgreeOn i (i + sz) m₂) :
    (m₁.read i sz).1 = (m₂.read i sz).1 := by
  rw [Memory.read_eq_map, Memory.read_eq_map]
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  exact h (i + k) (Nat.le_add_right i k) (by omega)

theorem Memory.wordAt_eq_of_agreeOn {m₁ m₂ : Memory} {i : Nat}
    (h : m₁.AgreeOn i (i + 32) m₂) :
    m₁.wordAt i = m₂.wordAt i := by
  unfold Memory.wordAt
  rw [Memory.read_eq_of_agreeOn h]

theorem Memory.read_write_exact (m : Memory) (i : Nat) (bs : Bytes) :
    ((m.write i bs).read i bs.length).1 = bs := by
  rw [Memory.read_eq_map]
  apply List.ext_getElem?
  intro k
  by_cases hk : k < bs.length
  · rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, List.getElem?_eq_getElem hk]
    rw [Memory.byteAt_write_in (Nat.le_add_right i k) (by omega), Nat.add_sub_cancel_left]
    simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
  · rw [List.getElem?_map, List.getElem?_eq_none (by rw [List.length_range]; omega),
      Option.map_none, List.getElem?_eq_none (Nat.le_of_not_lt hk)]

theorem Memory.read_write_drop (m : Memory) (i d : Nat) (bs : Bytes) (hd : d ≤ bs.length) :
    ((m.write i bs).read (i + d) (bs.length - d)).1 = bs.drop d := by
  rw [Memory.read_eq_map]
  apply List.ext_getElem?
  intro k
  by_cases hk : k < bs.length - d
  · have hdk : d + k < bs.length := by omega
    rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, List.getElem?_drop,
      List.getElem?_eq_getElem hdk]
    rw [Memory.byteAt_write_in (by omega) (by omega)]
    have hsub : i + d + k - i = d + k := by omega
    rw [hsub]
    simp only [List.getD, List.getElem?_eq_getElem hdk, Option.getD_some]
  · rw [List.getElem?_map, List.getElem?_eq_none (by rw [List.length_range]; omega),
      Option.map_none, List.getElem?_drop, List.getElem?_eq_none (by omega)]

theorem Memory.wordAt_write_self (m : Memory) (i : Nat) (x : U256) :
    (m.write i x.toBytes).wordAt i = x := by
  unfold Memory.wordAt
  have hlen : x.toBytes.length = 32 := rfl
  rw [← hlen, Memory.read_write_exact, U256.toU256_toBytes]

theorem Memory.wordAt_write_disjoint (m : Memory) (i₁ i₂ : Nat) (bs : Bytes)
    (hdisj : i₂ + bs.length ≤ i₁ ∨ i₁ + 32 ≤ i₂) :
    (m.write i₂ bs).wordAt i₁ = m.wordAt i₁ :=
  Memory.wordAt_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint m i₂ i₁ (i₁ + 32) bs hdisj)

/-- The 4 overlapping `MSTORE` sequence (`mstore(p + 0x26, salt)`, `mstore(p + 0x06, tickUpper)`,
`mstore(p + 0x03, tickLower)`, `mstore(p, owner)`) yields the exact 58-byte `encodePacked` key
buffer at `[p + 0x0c, p + 0x46)`. -/
theorem Memory.read_positionKey_58 (m : Memory) (p : Nat) (owner upper lower salt : U256) :
    let m1 := m.write (p + 0x26) salt.toBytes
    let m2 := m1.write (p + 0x06) upper.toBytes
    let m3 := m2.write (p + 0x03) lower.toBytes
    let m4 := m3.write p owner.toBytes
    (m4.read (p + 0x0c) 0x3a).1 =
      owner.toBytes.drop 12 ++ lower.toBytes.drop 29 ++ upper.toBytes.drop 29 ++ salt.toBytes := by
  intro m1 m2 m3 m4
  have hlo : owner.toBytes.length = 32 := rfl
  have hll : lower.toBytes.length = 32 := rfl
  have hlu : upper.toBytes.length = 32 := rfl
  have hls : salt.toBytes.length = 32 := rfl
  rw [show (0x3a : Nat) = 20 + 3 + 3 + 32 from rfl]
  rw [Memory.read_append, Memory.read_append, Memory.read_append]
  have h1 : (m4.read (p + 0x0c) 20).1 = owner.toBytes.drop 12 := by
    have hr := Memory.read_write_drop m3 p 12 owner.toBytes (by rw [hlo]; omega)
    rw [hlo] at hr
    rw [show p + 0x0c = p + 12 from rfl]
    exact hr
  have h2 : (m4.read (p + 0x0c + 20) 3).1 = lower.toBytes.drop 29 := by
    have hag : m4.AgreeOn (p + 0x0c + 20) (p + 0x0c + 20 + 3) m3 :=
      Memory.agreeOn_write_of_disjoint m3 p _ _ owner.toBytes (Or.inl (by rw [hlo]))
    rw [Memory.read_eq_of_agreeOn hag]
    have hr := Memory.read_write_drop m2 (p + 0x03) 29 lower.toBytes (by rw [hll]; omega)
    rw [hll] at hr
    rw [show p + 0x0c + 20 = p + 0x03 + 29 from rfl]
    exact hr
  have h3 : (m4.read (p + 0x0c + 20 + 3) 3).1 = upper.toBytes.drop 29 := by
    have hag43 : m4.AgreeOn (p + 0x0c + 20 + 3) (p + 0x0c + 20 + 3 + 3) m3 :=
      Memory.agreeOn_write_of_disjoint m3 p _ _ owner.toBytes (Or.inl (by rw [hlo]; omega))
    have hag32 : m3.AgreeOn (p + 0x0c + 20 + 3) (p + 0x0c + 20 + 3 + 3) m2 :=
      Memory.agreeOn_write_of_disjoint m2 (p + 0x03) _ _ lower.toBytes (Or.inl (by rw [hll]))
    rw [Memory.read_eq_of_agreeOn (hag43.trans hag32)]
    have hr := Memory.read_write_drop m1 (p + 0x06) 29 upper.toBytes (by rw [hlu]; omega)
    rw [hlu] at hr
    rw [show p + 0x0c + 20 + 3 = p + 0x06 + 29 from rfl]
    exact hr
  have h4 : (m4.read (p + 0x0c + 20 + 3 + 3) 32).1 = salt.toBytes := by
    have hag43 : m4.AgreeOn (p + 0x0c + 20 + 3 + 3) (p + 0x0c + 20 + 3 + 3 + 32) m3 :=
      Memory.agreeOn_write_of_disjoint m3 p _ _ owner.toBytes (Or.inl (by rw [hlo]; omega))
    have hag32 : m3.AgreeOn (p + 0x0c + 20 + 3 + 3) (p + 0x0c + 20 + 3 + 3 + 32) m2 :=
      Memory.agreeOn_write_of_disjoint m2 (p + 0x03) _ _ lower.toBytes (Or.inl (by rw [hll]; omega))
    have hag21 : m2.AgreeOn (p + 0x0c + 20 + 3 + 3) (p + 0x0c + 20 + 3 + 3 + 32) m1 :=
      Memory.agreeOn_write_of_disjoint m1 (p + 0x06) _ _ upper.toBytes (Or.inl (by rw [hlu]))
    rw [Memory.read_eq_of_agreeOn ((hag43.trans hag32).trans hag21)]
    have hr := Memory.read_write_exact m (p + 0x26) salt.toBytes
    rw [hls] at hr
    rw [show p + 0x0c + 20 + 3 + 3 = p + 0x26 from rfl]
    exact hr
  rw [h1, h2, h3, h4]

end Jaune

namespace Blanc.Lift

open Jaune

/-! ### Hashing words -/

/-- Hash a byte sequence with EVM `KECCAK256` as a `U256`. -/
def keccakBytes (bs : Bytes) : U256 :=
  bs.keccak

/-- Hash two contiguous 32-byte words `(a, b)` as in Solidity mapping-slot derivation. -/
def keccakTwoWords (a b : U256) : U256 :=
  keccakBytes (a.toBytes ++ b.toBytes)

/-! ### Word bytes round trip (hoisted from `PoolManager/Layout.lean`) -/

theorem UInt16.ofBytes_toNat (a b : UInt8) :
    ((a.toUInt16 <<< 8) ||| b.toUInt16).toNat = a.toNat * 256 + b.toNat := by
  have ha : a.toNat < 2 ^ 8 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 8 := b.toBitVec.isLt
  have h8 : (8 : UInt16).toNat % 16 = 8 := rfl
  have ha16 : a.toUInt16.toNat = a.toNat := rfl
  have hlo : (a.toUInt16 <<< 8).toNat = a.toNat * 2 ^ 8 := by
    rw [UInt16.toNat_shiftLeft, h8, Nat.shiftLeft_eq, ha16]
    exact Nat.mod_eq_of_lt (by omega)
  have hb16 : b.toUInt16.toNat = b.toNat := rfl
  rw [UInt16.toNat_or, hlo, hb16]
  have hor := (@Nat.shiftLeft_add_eq_or_of_lt 8 b.toNat hb a.toNat).symm
  rw [Nat.shiftLeft_eq] at hor
  exact hor

theorem UInt16.ofBytes_toBytes (a b : UInt8) :
    ((a.toUInt16 <<< 8) ||| b.toUInt16).toBytes = [a, b] := by
  have hxy := UInt16.ofBytes_toNat a b
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  simp only [UInt16.toBytes]
  refine List.cons.injEq _ _ _ _ |>.mpr ⟨?_, List.cons.injEq _ _ _ _ |>.mpr ⟨?_, rfl⟩⟩
  · rw [← UInt8.toNat_inj, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight,
      show (8 : UInt16).toNat % 16 = 8 from rfl, Nat.shiftRight_eq_div_pow, hxy]
    omega
  · rw [← UInt8.toNat_inj, UInt16.toNat_toUInt8, hxy]
    omega

theorem UInt32.ofBytes_toBytes (a b c d : UInt8) :
    (UInt32.ofBytes a b c d).toBytes = [a, b, c, d] := by
  rw [UInt32.ofBytes_eq_halves]
  change (((a.toUInt16 <<< 8) ||| b.toUInt16).toUInt32 <<< 16 |||
      ((c.toUInt16 <<< 8) ||| d.toUInt16).toUInt32).toBytes = [a, b, c, d]
  set hi := (a.toUInt16 <<< 8) ||| b.toUInt16
  set lo := (c.toUInt16 <<< 8) ||| d.toUInt16
  have hsum : (hi.toUInt32 <<< 16 ||| lo.toUInt32).toNat = hi.toNat * 65536 + lo.toNat := by
    have hhi : hi.toNat < 2 ^ 16 := hi.toBitVec.isLt
    have hlo : lo.toNat < 2 ^ 16 := lo.toBitVec.isLt
    have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
    have hhi32 : hi.toUInt32.toNat = hi.toNat := rfl
    have hsh : (hi.toUInt32 <<< 16).toNat = hi.toNat * 2 ^ 16 := by
      rw [UInt32.toNat_shiftLeft, h16, Nat.shiftLeft_eq, hhi32]
      exact Nat.mod_eq_of_lt (by omega)
    have hlo32 : lo.toUInt32.toNat = lo.toNat := rfl
    rw [UInt32.toNat_or, hsh, hlo32]
    have hor := (@Nat.shiftLeft_add_eq_or_of_lt 16 lo.toNat hlo hi.toNat).symm
    rw [Nat.shiftLeft_eq] at hor
    exact hor
  have h1 : ((hi.toUInt32 <<< 16 ||| lo.toUInt32) >>> 16).toUInt16 = hi := by
    rw [← UInt16.toNat_inj, UInt32.toNat_toUInt16, UInt32.toNat_shiftRight,
      show (16 : UInt32).toNat % 32 = 16 from rfl, Nat.shiftRight_eq_div_pow, hsum]
    have hhi : hi.toNat < 65536 := hi.toBitVec.isLt
    have hlo : lo.toNat < 65536 := lo.toBitVec.isLt
    omega
  have h2 : (hi.toUInt32 <<< 16 ||| lo.toUInt32).toUInt16 = lo := by
    rw [← UInt16.toNat_inj, UInt32.toNat_toUInt16, hsum]
    have hlo : lo.toNat < 65536 := lo.toBitVec.isLt
    omega
  simp only [UInt32.toBytes, h1, h2]
  rw [UInt16.ofBytes_toBytes, UInt16.ofBytes_toBytes]
  rfl

theorem UInt64.ofBytes_toBytes (a b c d e f g h : UInt8) :
    (UInt64.ofBytes a b c d e f g h).toBytes = [a, b, c, d, e, f, g, h] := by
  rw [UInt64.ofBytes_eq_halves]
  set hi := UInt32.ofBytes a b c d
  set lo := UInt32.ofBytes e f g h
  have hsum : (hi.toUInt64 <<< 32 ||| lo.toUInt64).toNat = hi.toNat * 2 ^ 32 + lo.toNat := by
    have hhi : hi.toNat < 2 ^ 32 := hi.toBitVec.isLt
    have hlo : lo.toNat < 2 ^ 32 := lo.toBitVec.isLt
    have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
    have hhi64 : hi.toUInt64.toNat = hi.toNat := rfl
    have hsh : (hi.toUInt64 <<< 32).toNat = hi.toNat * 2 ^ 32 := by
      rw [UInt64.toNat_shiftLeft, h32, Nat.shiftLeft_eq, hhi64]
      exact Nat.mod_eq_of_lt (by omega)
    have hlo64 : lo.toUInt64.toNat = lo.toNat := rfl
    rw [UInt64.toNat_or, hsh, hlo64]
    have hor := (@Nat.shiftLeft_add_eq_or_of_lt 32 lo.toNat hlo hi.toNat).symm
    rw [Nat.shiftLeft_eq] at hor
    exact hor
  have h1 : ((hi.toUInt64 <<< 32 ||| lo.toUInt64) >>> 32).toUInt32 = hi := by
    rw [← UInt32.toNat_inj, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
      show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow, hsum]
    have hhi : hi.toNat < 2 ^ 32 := hi.toBitVec.isLt
    have hlo : lo.toNat < 2 ^ 32 := lo.toBitVec.isLt
    omega
  have h2 : (hi.toUInt64 <<< 32 ||| lo.toUInt64).toUInt32 = lo := by
    rw [← UInt32.toNat_inj, UInt64.toNat_toUInt32, hsum]
    have hlo : lo.toNat < 2 ^ 32 := lo.toBitVec.isLt
    omega
  simp only [UInt64.toBytes, h1, h2]
  rw [UInt32.ofBytes_toBytes, UInt32.ofBytes_toBytes]
  rfl

theorem Bytes.toBytes_toU256 (bs : Bytes) (hlen : bs.length = 32) :
    (Bytes.toU256 bs).toBytes = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31, bs'⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp only [List.length_nil, List.length_cons, Nat.reduceAdd] at hlen; try cases hlen
  cases bs' with
  | cons _ _ => cases hlen
  | nil =>
    change (Bytes.toU256.go 0 0 0 0
      (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
       b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 ::
       b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 ::
       [b24, b25, b26, b27, b28, b29, b30, b31])).toBytes = _
    rw [Bytes.toU256_go_eight_cons, Bytes.toU256_go_eight_cons,
      Bytes.toU256_go_eight_cons, Bytes.toU256_go_eight]
    simp only [U256.toBytes, U128.toBytes, UInt64.ofBytes_toBytes, List.cons_append,
      List.nil_append]

theorem Memory.read_wordAt_bytes (m : Memory) (i : Nat) :
    (m.read i 32).1 = (m.wordAt i).toBytes := by
  have h : (m.wordAt i).toBytes = (Bytes.toU256 (m.read i 32).1).toBytes := rfl
  rw [h, Bytes.toBytes_toU256 _ (m.read_length i 32)]

end Blanc.Lift
