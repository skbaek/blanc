import Blanc.Nitro.Check.Strings
import Blanc.Nitro.Wavm.Witness

/-!
# Paths in a Merkle tree

`fold_opens`: a path that leads to the root of a tree shows the leaf that is there, and it is the
true path. `fold_update`: the true path with another leaf leads to the root of the changed tree.
-/

namespace Blanc.Nitro.Check

open Jaune

variable {strings : Bytes → Prop} {tag : String} {leaf : Nat → Commitment}

theorem merkleNode_succ (height index : Nat) :
    merkleNode tag leaf (height + 1) index =
      node tag (merkleNode tag leaf height (2 * index)) (merkleNode tag leaf height (2 * index + 1)) :=
  rfl

theorem length_merkleNode (lengths : ∀ index, (leaf index).bytes.length = 32) :
    ∀ height index, (merkleNode tag leaf height index).bytes.length = 32
  | 0, index => lengths index
  | _ + 1, _ => Commitment.length_keccak _

theorem node_left {a b : Commitment} (h : (node tag a b).Within strings) : a.Within strings :=
  h.content.left.right

theorem node_right {a b : Commitment} (h : (node tag a b).Within strings) : b.Within strings :=
  h.content.right

theorem node_open (apart : NoCollision strings) {a b c d : Commitment}
    (hab : (node tag a b).Within strings) (hcd : (node tag c d).Within strings)
    (same : (node tag a b).bytes = (node tag c d).bytes)
    (length : a.bytes.length = c.bytes.length) : a.bytes = c.bytes ∧ b.bytes = d.bytes := by
  have h := append_split (apart.open hab hcd same) (by
    rw [Commitment.bytes_append, Commitment.bytes_append, List.length_append, List.length_append, length])
  exact ⟨(append_split h.1 rfl).2, h.2⟩

/-- A node below another one is made from fewer strings. -/
theorem merkleNode_within {height : Nat} :
    ∀ {count index : Nat}, (merkleNode tag leaf (height + count) index).Within strings →
      ∀ below < 2 ^ count, (merkleNode tag leaf height (2 ^ count * index + below)).Within strings
  | 0, index, h, below, small => by
    rw [Nat.pow_zero, Nat.lt_one_iff] at small
    rwa [small, Nat.pow_zero, Nat.one_mul]
  | count + 1, index, h, below, small => by
    rw [Nat.pow_succ] at small ⊢
    rcases Nat.lt_or_ge below (2 ^ count) with low | high
    · have := merkleNode_within (node_left h) below low
      rwa [← Nat.mul_assoc] at this
    · have := merkleNode_within (node_right h) (below - 2 ^ count) (by omega)
      rwa [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one, Nat.add_assoc,
        Nat.add_sub_cancel' high] at this

/-- The position next to another one. -/
theorem xor_one (index : Nat) : index ^^^ 1 = if index % 2 = 0 then index + 1 else index - 1 := by
  have low : (index ^^^ 1) % 2 = (index % 2 + 1) % 2 := by
    have h := Nat.xor_mod_two_pow (a := index) (b := 1) (n := 1)
    rw [Nat.pow_one] at h
    rw [h]
    rcases Nat.mod_two_eq_zero_or_one index with zero | one
    · rw [zero]
      rfl
    · rw [one]
      rfl
  have high : (index ^^^ 1) / 2 = index / 2 := by
    rw [Nat.xor_div_two]
    exact Nat.xor_zero _
  split <;> omega

/-- The hashes next to the path from a position in a layer, for this layer and those above it. -/
def beside (tag : String) (leaf : Nat → Commitment) : (count layer index : Nat) → List Hash32
  | 0, _, _ => []
  | count + 1, layer, index =>
    (merkleNode tag leaf layer (index ^^^ 1)).digest :: beside tag leaf count (layer + 1) (index / 2)

theorem length_beside : ∀ count layer index, (beside tag leaf count layer index).length = count
  | 0, _, _ => rfl
  | count + 1, _, _ => congrArg (· + 1) (length_beside count _ _)

/-- What cannot be taken for an inner node of the tree. -/
def NoNode (strings : Bytes → Prop) (tag : String) (shown : Commitment) : Prop :=
  ∀ a b : Commitment, a.bytes.length = 32 → b.bytes.length = 32 → (node tag a b).Within strings →
    shown.bytes ≠ (node tag a b).bytes

theorem noNode_zeroHash (clear : NoZero strings) (mem : tag ∈ zeroTags) :
    NoNode strings tag zeroHash :=
  fun _ _ _ _ within same => clear.ne_zero within (.pair mem) (same.symm.trans zeroHash_bytes)

theorem noNode_keccak (apart : NoCollision strings) {content : Commitment}
    (within : content.keccak.Within strings)
    (length : content.bytes.length ≠ (Chain.asciiBytes tag).length + 64) :
    NoNode strings tag content.keccak := by
  intro a b ha hb h same
  apply length
  rw [apart.open within h same, Commitment.bytes_append, Commitment.bytes_append, List.length_append,
    List.length_append, ha, hb]
  rfl

/-- What a path starts from is hashed on the way. -/
theorem fold_within : ∀ {path : List Hash32} {index : Nat} {shown root : Commitment},
    fold tag index shown path = some root → root.Within strings → shown.Within strings
  | [], index, shown, root, folded, h => by
    unfold fold at folded
    split at folded
    · cases folded
      exact h
    · cases folded
  | sibling :: path, index, shown, root, folded, h => by
    unfold fold at folded
    have := fold_within folded h
    split at this
    · exact node_left this
    · exact node_right this

/-- Each node on a path to the root of a tree is the one of the tree. -/
private theorem fold_inner (apart : NoCollision strings) {height : Nat}
    (tree : (merkleNode tag leaf height 0).Within strings)
    (lengths : ∀ index, (leaf index).bytes.length = 32)
    (leaves : ∀ index < 2 ^ height, NoNode strings tag (leaf index)) :
    ∀ {path : List Hash32} {index : Nat} {shown root : Commitment},
      fold tag index shown path = some root → root.Within strings → shown.bytes.length = 32 →
      root.bytes = (merkleNode tag leaf height 0).bytes →
      ∃ layer, layer + path.length = height ∧ index < 2 ^ path.length ∧
        shown.bytes = (merkleNode tag leaf layer index).bytes ∧
        path = beside tag leaf path.length layer index
  | [], index, shown, root, folded, _, _, same => by
    unfold fold at folded
    split at folded
    · rename_i zero
      cases folded
      subst zero
      exact ⟨height, rfl, Nat.one_pos, same, rfl⟩
    · cases folded
  | sibling :: path, index, shown, root, folded, within, length, same => by
    unfold fold at folded
    dsimp only at folded
    obtain ⟨layer, total, small, here, rest⟩ := fold_inner apart tree lengths leaves folded within
      (by split <;> exact Commitment.length_keccak _) same
    have shownWithin := fold_within folded within
    cases layer with
    | zero =>
      exfalso
      rw [Nat.zero_add] at total
      rw [total] at small
      split at here
      · exact leaves _ small _ _ length (length_word _) (by rwa [ite_eq_left ‹_›] at shownWithin) here.symm
      · exact leaves _ small _ _ (length_word _) length (by rwa [ite_eq_right ‹_›] at shownWithin) here.symm
    | succ layer =>
      have inTree : (merkleNode tag leaf (layer + 1) (index / 2)).Within strings := by
        have := merkleNode_within (count := path.length) (index := 0) (by rwa [total]) _ small
        rwa [Nat.mul_zero, Nat.zero_add] at this
      have big : index < 2 ^ (path.length + 1) := by
        rw [Nat.pow_succ]
        omega
      refine ⟨layer, by rw [List.length_cons]; omega, big, ?_⟩
      have next := length_merkleNode (tag := tag) lengths layer
      rw [merkleNode_succ] at here inTree
      rw [List.length_cons, beside, ← rest, xor_one]
      split at here
      · rename_i even
        rw [ite_eq_left even] at shownWithin ⊢
        obtain ⟨one, two⟩ := node_open apart shownWithin inTree here (length.trans (next _).symm)
        rw [show 2 * (index / 2) = index by omega] at one two
        refine ⟨one, congrArg (· :: path) ?_⟩
        rw [← digest_word sibling]
        exact congrArg Bytes.toU256 two
      · rename_i odd
        rw [ite_eq_right odd] at shownWithin ⊢
        obtain ⟨one, two⟩ :=
          node_open apart shownWithin inTree here ((length_word _).trans (next _).symm)
        rw [show 2 * (index / 2) + 1 = index by omega] at two
        rw [show 2 * (index / 2) = index - 1 by omega] at one
        refine ⟨two, congrArg (· :: path) ?_⟩
        rw [← digest_word sibling]
        exact congrArg Bytes.toU256 one

/-- A path to the root of a tree shows the leaf at its position, and it is the path of the tree. -/
theorem fold_opens (apart : NoCollision strings) {height : Nat}
    (tree : (merkleNode tag leaf height 0).Within strings)
    (lengths : ∀ index, (leaf index).bytes.length = 32)
    (leaves : ∀ index < 2 ^ height, NoNode strings tag (leaf index))
    {path : List Hash32} {index : Nat} {shown root : Commitment}
    (folded : fold tag index shown path = some root) (within : root.Within strings)
    (length : shown.bytes.length = 32) (noNode : NoNode strings tag shown)
    (same : root.bytes = (merkleNode tag leaf height 0).bytes) :
    index < 2 ^ height ∧ shown.bytes = (leaf index).bytes ∧ path = beside tag leaf height 0 index := by
  obtain ⟨layer, total, small, here, rest⟩ :=
    fold_inner apart tree lengths leaves folded within length same
  cases layer with
  | zero =>
    rw [Nat.zero_add] at total
    rw [total] at small rest
    exact ⟨small, here, rest⟩
  | succ layer =>
    have inTree := merkleNode_within (count := path.length) (index := 0) (by rwa [total]) _ small
    rw [Nat.mul_zero, Nat.zero_add, merkleNode_succ] at inTree
    have next := length_merkleNode (tag := tag) lengths layer
    exact absurd here (noNode _ _ (next _) (next _) inTree)

/-- Nodes that are not above a leaf do not depend on it. -/
theorem merkleNode_congr {other : Nat → Commitment} {position : Nat}
    (same : ∀ index, index ≠ position → other index = leaf index) :
    ∀ height index, position / 2 ^ height ≠ index →
      merkleNode tag other height index = merkleNode tag leaf height index
  | 0, index, apart => same index fun h => apart (by rw [h, Nat.pow_zero, Nat.div_one])
  | height + 1, index, apart => by
    have half : position / 2 ^ (height + 1) = position / 2 ^ height / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [half] at apart
    rw [merkleNode_succ, merkleNode_succ, merkleNode_congr same height _ (by omega),
      merkleNode_congr same height _ (by omega)]

/-- The neighbour of a node above a position is not above it. -/
theorem neighbour {position layer index : Nat} (place : index = position / 2 ^ layer) :
    position / 2 ^ layer ≠ index ^^^ 1 := by
  rw [← place, xor_one]
  split <;> omega

/-- The hashes next to a path do not depend on the leaf that it starts from. -/
theorem beside_congr {other : Nat → Commitment} {position : Nat}
    (same : ∀ index, index ≠ position → other index = leaf index) :
    ∀ {count layer index : Nat}, index = position / 2 ^ layer →
      beside tag other count layer index = beside tag leaf count layer index
  | 0, _, _, _ => rfl
  | count + 1, layer, index, place => by
    rw [beside, beside, merkleNode_congr same layer _ (neighbour place), beside_congr same
      (by rw [place, Nat.pow_succ, Nat.div_div_eq_div_mul])]

theorem merkleProof_congr {other : Nat → Commitment} {position height : Nat}
    (same : ∀ index, index ≠ position → other index = leaf index) :
    merkleProof tag other height position = merkleProof tag leaf height position := by
  unfold merkleProof
  refine congrArg (fun parts => number 1 height ++ join parts) (List.map_congr_left fun layer _ => ?_)
  exact merkleNode_congr same layer _ (neighbour rfl)

/-- One step up the path of a tree with another leaf. -/
private theorem fold_update_step {other : Nat → Commitment} {position : Nat}
    (same : ∀ index, index ≠ position → other index = leaf index)
    (lengths : ∀ index, (leaf index).bytes.length = 32) {layer index : Nat} {shown : Commitment}
    (place : index = position / 2 ^ layer)
    (here : shown.bytes = (merkleNode tag other layer index).bytes) :
    (if index % 2 = 0 then node tag shown (word (merkleNode tag leaf layer (index ^^^ 1)).digest)
      else node tag (word (merkleNode tag leaf layer (index ^^^ 1)).digest) shown).bytes =
      (merkleNode tag other (layer + 1) (index / 2)).bytes := by
  have sibling : (word (merkleNode tag leaf layer (index ^^^ 1)).digest).bytes =
      (merkleNode tag other layer (index ^^^ 1)).bytes := by
    rw [merkleNode_congr same layer _ (neighbour place)]
    exact Commitment.toBytes_digest (length_merkleNode lengths _ _)
  rw [merkleNode_succ]
  rw [xor_one] at sibling ⊢
  split
  · rename_i even
    rw [ite_eq_left even] at sibling
    rw [show 2 * (index / 2) = index by omega]
    unfold node
    rw [Commitment.bytes_keccak, Commitment.bytes_keccak, Commitment.bytes_append,
      Commitment.bytes_append, Commitment.bytes_append, Commitment.bytes_append, here, sibling]
  · rename_i odd
    rw [ite_eq_right odd] at sibling
    rw [show 2 * (index / 2) + 1 = index by omega, show 2 * (index / 2) = index - 1 by omega]
    unfold node
    rw [Commitment.bytes_keccak, Commitment.bytes_keccak, Commitment.bytes_append,
      Commitment.bytes_append, Commitment.bytes_append, Commitment.bytes_append, here, sibling]

/-- The path of a tree with another leaf leads to the root of the tree with that leaf. -/
private theorem fold_update_inner {other : Nat → Commitment} {position : Nat}
    (same : ∀ index, index ≠ position → other index = leaf index)
    (lengths : ∀ index, (leaf index).bytes.length = 32) :
    ∀ {count layer index : Nat} {shown : Commitment}, index < 2 ^ count →
      index = position / 2 ^ layer →
      shown.bytes = (merkleNode tag other layer index).bytes →
      ∃ root, fold tag index shown (beside tag leaf count layer index) = some root ∧
        root.bytes = (merkleNode tag other (layer + count) 0).bytes
  | 0, layer, index, shown, small, _, here => by
    rw [Nat.pow_zero, Nat.lt_one_iff] at small
    subst small
    exact ⟨shown, rfl, here⟩
  | count + 1, layer, index, shown, small, place, here => by
    unfold beside fold
    rw [Nat.add_comm count, ← Nat.add_assoc]
    exact fold_update_inner same lengths (by rw [Nat.pow_succ] at small; omega)
      (by rw [place, Nat.pow_succ, Nat.div_div_eq_div_mul]) (fold_update_step same lengths place here)

private theorem fold_update_within_inner {other : Nat → Commitment} {position : Nat}
    (same : ∀ index, index ≠ position → other index = leaf index)
    (lengths : ∀ index, (leaf index).bytes.length = 32) :
    ∀ {count layer index : Nat} {shown root : Commitment}, index < 2 ^ count →
      index = position / 2 ^ layer →
      shown.bytes = (merkleNode tag other layer index).bytes →
      (merkleNode tag leaf (layer + count) 0).Within strings →
      (merkleNode tag other layer index).Within strings →
      fold tag index shown (beside tag leaf count layer index) = some root → root.Within strings →
      (merkleNode tag other (layer + count) 0).Within strings
  | 0, layer, index, shown, root, small, _, _, _, below, _, _ => by
    rw [Nat.pow_zero, Nat.lt_one_iff] at small
    rwa [small] at below
  | count + 1, layer, index, shown, root, small, place, here, tree, below, folded, held => by
    unfold beside fold at folded
    dsimp only at folded
    have sibling : (merkleNode tag other layer (index ^^^ 1)).Within strings := by
      rw [merkleNode_congr same layer _ (neighbour place)]
      have := merkleNode_within tree (index ^^^ 1) (by
        rw [Nat.pow_succ] at small ⊢
        rw [xor_one]
        split <;> omega)
      rwa [Nat.mul_zero, Nat.zero_add] at this
    have step := fold_update_step same lengths place here
    rw [Nat.add_comm count, ← Nat.add_assoc] at tree ⊢
    refine fold_update_within_inner same lengths (by rw [Nat.pow_succ] at small; omega)
      (by rw [place, Nat.pow_succ, Nat.div_div_eq_div_mul]) step tree ?_ folded held
    have self := fold_within folded held
    have known : strings ((tag : Commitment) ++ merkleNode tag other layer (2 * (index / 2)) ++
        merkleNode tag other layer (2 * (index / 2) + 1)).bytes := by
      have children : (merkleNode tag other layer (2 * (index / 2))).bytes =
          (if index % 2 = 0 then shown
            else word (merkleNode tag leaf layer (index ^^^ 1)).digest).bytes ∧
          (merkleNode tag other layer (2 * (index / 2) + 1)).bytes =
          (if index % 2 = 0 then word (merkleNode tag leaf layer (index ^^^ 1)).digest
            else shown).bytes := by
        have there : (word (merkleNode tag leaf layer (index ^^^ 1)).digest).bytes =
            (merkleNode tag other layer (index ^^^ 1)).bytes := by
          rw [merkleNode_congr same layer _ (neighbour place)]
          exact Commitment.toBytes_digest (length_merkleNode lengths _ _)
        rw [xor_one] at there ⊢
        split
        · rename_i even
          rw [ite_eq_left even] at there
          rw [show 2 * (index / 2) = index by omega]
          exact ⟨here.symm, there.symm⟩
        · rename_i odd
          rw [ite_eq_right odd] at there
          rw [show 2 * (index / 2) + 1 = index by omega, show 2 * (index / 2) = index - 1 by omega]
          exact ⟨there.symm, here.symm⟩
      rw [Commitment.bytes_append, Commitment.bytes_append, children.1, children.2]
      split at self
      · rw [ite_eq_left ‹_›, ite_eq_left ‹_›]
        exact self.self
      · rw [ite_eq_right ‹_›, ite_eq_right ‹_›]
        exact self.self
    refine Commitment.Within.keccak (.append (.append (.raw _) ?_) ?_) known
    · rcases Nat.mod_two_eq_zero_or_one index with even | odd
      · rwa [show 2 * (index / 2) = index by omega]
      · rwa [xor_one, ite_eq_right (by omega), show index - 1 = 2 * (index / 2) by omega] at sibling
    · rcases Nat.mod_two_eq_zero_or_one index with even | odd
      · rwa [xor_one, ite_eq_left even, show index + 1 = 2 * (index / 2) + 1 by omega] at sibling
      · rwa [show 2 * (index / 2) + 1 = index by omega]

/-- The path of a leaf in a tree leads to the root of the tree in which only this leaf is
changed. -/
theorem fold_update {other : Nat → Commitment} {index height : Nat} {shown : Commitment}
    (small : index < 2 ^ height) (lengths : ∀ index, (leaf index).bytes.length = 32)
    (same : ∀ position, position ≠ index → other position = leaf position)
    (here : shown.bytes = (other index).bytes) :
    ∃ root, fold tag index shown (beside tag leaf height 0 index) = some root ∧
      root.bytes = (merkleNode tag other height 0).bytes := by
  have := fold_update_inner (tag := tag) same lengths (layer := 0) small
    (by rw [Nat.pow_zero, Nat.div_one]) here
  rwa [Nat.zero_add] at this

/-- The strings of the changed tree are those of the tree and those that were hashed for the new
root. -/
theorem fold_update_within {other : Nat → Commitment} {index height : Nat} {root : Commitment}
    (small : index < 2 ^ height) (lengths : ∀ index, (leaf index).bytes.length = 32)
    (same : ∀ position, position ≠ index → other position = leaf position)
    (tree : (merkleNode tag leaf height 0).Within strings)
    (folded : fold tag index (other index) (beside tag leaf height 0 index) = some root)
    (held : root.Within strings) : (merkleNode tag other height 0).Within strings := by
  have := fold_update_within_inner (tag := tag) same lengths (layer := 0) small
    (by rw [Nat.pow_zero, Nat.div_one]) rfl (by rwa [Nat.zero_add]) (fold_within folded held) folded
    held
  rwa [Nat.zero_add] at this

/-! ## Trees over a list -/

theorem length_leafAt {leaves : List Commitment} (lengths : ∀ leaf ∈ leaves, leaf.bytes.length = 32)
    (index : Nat) : (leafAt leaves index).bytes.length = 32 := by
  unfold leafAt
  rw [List.getD_eq_getElem?_getD]
  cases h : leaves[index]? with
  | none => rfl
  | some leaf => exact lengths leaf (List.mem_of_getElem? h)

theorem leafAt_set {leaves : List Commitment} {index : Nat} {new : Commitment} (position : Nat)
    (other : position ≠ index) : leafAt (leaves.set index new) position = leafAt leaves position := by
  unfold leafAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne other.symm]

theorem lt_pow_clog {index length : Nat} (h : index < length) : index < 2 ^ Nat.clog 2 length :=
  Nat.lt_of_lt_of_le h (Nat.le_pow_clog (by decide) _)

end Blanc.Nitro.Check
