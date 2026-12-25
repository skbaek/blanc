import Blanc.Nitro.Check.Execute
import Blanc.Nitro.Check.Merkle

/-!
# The end of a Merkle tree over a list

How the root changes if an item is added at the end of the list or the last one is removed. A tree
that is full gets one more layer, and one whose last item starts a layer of its own loses it.
-/

namespace Blanc.Nitro.Check

open Jaune

variable {strings : Bytes → Prop} {tag : String} {leaf : Nat → Commitment}

/-! ## Powers of two -/

theorem pow_clog_iff {value : Nat} : 2 ^ Nat.clog 2 value = value ↔ value.isPowerOfTwo := by
  constructor
  · exact fun same => ⟨_, same.symm⟩
  · rintro ⟨height, rfl⟩
    rw [Nat.clog_pow _ _ (by decide)]

theorem powerOfTwo_iff {value : Nat} : powerOfTwo value = true ↔ 2 ^ Nat.clog 2 value = value := by
  rw [pow_clog_iff, powerOfTwo, decide_eq_true_iff]
  exact Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo

/-- A tree with room for one more keeps its height. -/
theorem clog_succ {value : Nat} (room : 2 ^ Nat.clog 2 value ≠ value) :
    Nat.clog 2 (value + 1) = Nat.clog 2 value := by
  have := Nat.le_pow_clog (b := 2) (by decide) value
  exact Nat.le_antisymm (Nat.clog_le_of_le_pow (by omega)) (Nat.clog_mono_right 2 (by omega))

/-- A full tree gets one more layer. -/
theorem clog_succ_pow (height : Nat) : Nat.clog 2 (2 ^ height + 1) = height + 1 := by
  refine Nat.le_antisymm (Nat.clog_le_of_le_pow ?_) ?_
  · have := Nat.two_pow_pos height
    rw [Nat.pow_succ]
    omega
  · by_contra low
    have := (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mp (Nat.le_of_lt_succ (Nat.lt_of_not_le low))
    omega

/-! ## Leaves -/

theorem leafAt_append_lt {items : List Commitment} {new : Commitment} {index : Nat}
    (small : index < items.length) : leafAt (items ++ [new]) index = leafAt items index := by
  rw [leafAt, leafAt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left small]

theorem leafAt_ge {items : List Commitment} {index : Nat} (big : items.length ≤ index) :
    leafAt items index = zeroHash := by
  rw [leafAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none big]
  rfl

theorem leafAt_append_self {items : List Commitment} {new : Commitment} :
    leafAt (items ++ [new]) items.length = new := by
  rw [leafAt, List.getD_eq_getElem?_getD, List.getElem?_concat_length]
  rfl

theorem leafAt_append_ne {items : List Commitment} {new : Commitment} {index : Nat}
    (other : index ≠ items.length) : leafAt (items ++ [new]) index = leafAt items index := by
  rcases Nat.lt_or_gt_of_ne other with small | big
  · exact leafAt_append_lt small
  · rw [leafAt_ge big.le, leafAt_ge (by rw [List.length_append]; exact big)]

/-- A node depends only on the leaves below it. -/
theorem merkleNode_below {other : Nat → Commitment} : ∀ {height index : Nat},
    (∀ position, index * 2 ^ height ≤ position → position < (index + 1) * 2 ^ height →
      other position = leaf position) →
      merkleNode tag other height index = merkleNode tag leaf height index
  | 0, index, same => same index (by omega) (by omega)
  | height + 1, index, same => by
    rw [Nat.pow_succ] at same
    have wide : ∀ a, a * (2 ^ height * 2) = 2 * a * 2 ^ height := fun a => by
      rw [Nat.mul_comm (2 ^ height), ← Nat.mul_assoc, Nat.mul_comm a]
    rw [wide, wide, Nat.mul_add] at same
    rw [merkleNode_succ, merkleNode_succ,
      merkleNode_below fun position low high => same position low
        (Nat.lt_of_lt_of_le high (Nat.mul_le_mul_right _ (by omega))),
      merkleNode_below fun position low high => same position
        ((Nat.mul_le_mul_right _ (by omega)).trans low) high]

/-- The root of an empty tree. -/
def emptyNode (tag : String) (height : Nat) : Commitment :=
  merkleNode tag (fun _ => zeroHash) height 0

theorem emptyNode_eq (height index : Nat) :
    merkleNode tag (fun _ => zeroHash) height index = emptyNode tag height := by
  unfold emptyNode
  induction height generalizing index with
  | zero => rfl
  | succ height ih => rw [merkleNode_succ, merkleNode_succ, ih, ih (2 * index + 1), ih (2 * 0 + 1)]

theorem node_congr {a b c d : Commitment} (first : a.bytes = c.bytes) (second : b.bytes = d.bytes) :
    (node tag a b).bytes = (node tag c d).bytes := by
  unfold node
  rw [Commitment.bytes_keccak, Commitment.bytes_keccak, Commitment.bytes_append,
    Commitment.bytes_append, Commitment.bytes_append, Commitment.bytes_append, first, second]

theorem node_digest {a b : Hash32} {c d : Commitment} (first : a.toBytes = c.bytes)
    (second : b.toBytes = d.bytes) :
    (node tag (word a) (word b)).digest.toBytes = (node tag c d).bytes :=
  (Commitment.toBytes_digest (Commitment.length_keccak _)).trans (node_congr first second)

/-! ## A new last item -/

variable {items : List Commitment} {new : Commitment}

/-- If there is room in the tree, the new item takes the first empty place. -/
theorem fold_append (room : 2 ^ Nat.clog 2 items.length ≠ items.length)
    (lengths : ∀ item ∈ items, item.bytes.length = 32) {shown : Commitment}
    (same : shown.bytes = new.bytes) :
    ∃ root, fold tag items.length shown (beside tag (leafAt items) (Nat.clog 2 items.length) 0
        items.length) = some root ∧ root.bytes = (merkleRoot tag (items ++ [new])).bytes := by
  have small : items.length < 2 ^ Nat.clog 2 items.length :=
    Nat.lt_of_le_of_ne (Nat.le_pow_clog (by decide) _) room.symm
  obtain ⟨root, folded, equal⟩ := fold_update (tag := tag) (other := leafAt (items ++ [new])) small
    (length_leafAt lengths) (fun _ other => leafAt_append_ne other)
    (same.trans (by rw [leafAt_append_self]))
  refine ⟨root, folded, equal.trans ?_⟩
  rw [merkleRoot, List.length_append, List.length_singleton, clog_succ room]

/-- The new part of a tree that has grown: `added` is the node above the new item and `zero` that of
an empty tree of the same height. -/
theorem growTree_eq {root : Hash32} {left : Commitment} (below : root.toBytes = left.bytes) :
    ∀ {height layer : Nat} {added zero : Hash32},
      (∀ position, 2 ^ (layer + height) < position → leaf position = zeroHash) →
      added.toBytes = (merkleNode "Module merkle tree:" leaf layer (2 ^ height)).bytes →
      zero.toBytes = (emptyNode "Module merkle tree:" layer).bytes →
      (growTree root height added zero).toBytes = (node "Module merkle tree:" left
        (merkleNode "Module merkle tree:" leaf (layer + height) 1)).bytes
  | 0, layer, added, zero, _, here, _ => node_digest below here
  | height + 1, layer, added, zero, empty, here, blank => by
    unfold growTree
    rw [Nat.add_comm height, ← Nat.add_assoc] at empty ⊢
    refine growTree_eq below empty ?_ ?_
    · rw [merkleNode_succ, ← Nat.pow_succ']
      refine node_digest here (blank.trans ?_)
      rw [← emptyNode_eq layer (2 ^ (height + 1) + 1)]
      refine congrArg _ (merkleNode_below fun position low _ => (empty position ?_).symm)
      refine Nat.lt_of_lt_of_le ?_ low
      rw [Nat.add_mul, ← Nat.pow_add, Nat.add_right_comm layer, Nat.add_comm (height + 1),
        Nat.add_assoc]
      have := Nat.two_pow_pos layer
      omega
    · rw [emptyNode, merkleNode_succ, emptyNode_eq, emptyNode_eq]
      exact node_digest blank blank

/-- If the tree is full, it gets a second half with the new item. -/
theorem growTree_append {height : Nat} (full : items.length = 2 ^ height) {root added : Hash32}
    (below : root.toBytes = (merkleRoot "Module merkle tree:" items).bytes)
    (here : added.toBytes = new.bytes) :
    (growTree root height added 0).toBytes =
      (merkleRoot "Module merkle tree:" (items ++ [new])).bytes := by
  have grown := growTree_eq (leaf := leafAt (items ++ [new])) below (height := height) (layer := 0)
    (added := added) (zero := 0) (fun position big => leafAt_ge (by
      rw [List.length_append, List.length_singleton, full]
      rwa [Nat.zero_add] at big)) (here.trans (by
        rw [← full]
        exact congrArg _ leafAt_append_self.symm)) zeroHash_bytes.symm
  rw [grown, merkleRoot, merkleRoot, List.length_append, List.length_singleton, full, clog_succ_pow,
    merkleNode_succ, Nat.zero_add, Nat.clog_pow _ _ (by decide)]
  refine node_congr (congrArg _ (merkleNode_below fun position _ small => ?_)) rfl
  exact (leafAt_append_lt (by rw [full]; omega)).symm

/-! ## Without the last item -/

theorem getLast_beside : ∀ {count layer index : Nat}, (beside tag leaf (count + 1) layer index).getLast? =
    some (merkleNode tag leaf (layer + count) ((index / 2 ^ count) ^^^ 1)).digest
  | 0, layer, index => by
    rw [Nat.pow_zero, Nat.div_one]
    rfl
  | count + 1, layer, index => by
    rw [beside, beside, List.getLast?_cons_cons, ← beside, getLast_beside, Nat.div_div_eq_div_mul,
      ← Nat.pow_succ', Nat.add_assoc, Nat.add_comm 1]

/-- If the last item is alone in its half, the other half is the whole tree without it. -/
theorem getLast_remove {last : Commitment} (alone : 2 ^ Nat.clog 2 items.length = items.length)
    (lengths : ∀ item ∈ items ++ [last], item.bytes.length = 32) :
    ∃ root, (beside tag (leafAt (items ++ [last])) (Nat.clog 2 (items ++ [last]).length) 0
        items.length).getLast? = some root ∧ root.toBytes = (merkleRoot tag items).bytes := by
  rw [List.length_append, List.length_singleton]
  generalize high : Nat.clog 2 items.length = height at alone
  rw [← alone, clog_succ_pow, getLast_beside, Nat.div_self (Nat.two_pow_pos _)]
  refine ⟨_, rfl, (Commitment.toBytes_digest (length_merkleNode (length_leafAt lengths) _ _)).trans ?_⟩
  rw [merkleRoot, high, Nat.zero_add]
  refine congrArg _ (merkleNode_below fun position _ small => leafAt_append_lt ?_)
  rw [← alone]
  exact small.trans_eq (Nat.one_mul _)

/-- Otherwise the last item gives way to an empty place. -/
theorem fold_remove {last : Commitment} (room : 2 ^ Nat.clog 2 items.length ≠ items.length)
    (lengths : ∀ item ∈ items ++ [last], item.bytes.length = 32) :
    ∃ root, fold tag items.length zeroHash (beside tag (leafAt (items ++ [last]))
        (Nat.clog 2 (items ++ [last]).length) 0 items.length) = some root ∧
      root.bytes = (merkleRoot tag items).bytes := by
  rw [List.length_append, List.length_singleton, clog_succ room]
  exact fold_update (Nat.lt_of_le_of_ne (Nat.le_pow_clog (by decide) _) room.symm)
    (length_leafAt lengths) (fun _ other => (leafAt_append_ne other).symm)
    (by rw [leafAt_ge (Nat.le_refl _)])

end Blanc.Nitro.Check
