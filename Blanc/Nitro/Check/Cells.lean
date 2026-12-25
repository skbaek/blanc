import Blanc.Nitro.Check.Parse

/-!
# Reading and writing memory

A memory is a tree over words of 32 bytes, `cells`. The programs open one word or two, and after a
write they work out the root of the changed tree: `yields_memory`, `yields_write`.
-/

namespace Blanc.Nitro.Check

open Jaune

/-! ## The bytes -/

/-- The 32 bytes at each leaf of a memory. -/
def cells (content : Bytes) (position : Nat) : Bytes := content.sliceD (32 * position) 32 0

theorem getElem?_sliceD {α : Type} {d : α} {l : List α} : ∀ {size start i : Nat}, i < size →
    (l.sliceD start size d)[i]? = some (l.getD (start + i) d)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | size + 1, start, 0, _ => by
    rw [List.sliceD_succ]
    rfl
  | size + 1, start, i + 1, h => by
    rw [List.sliceD_succ, List.getElem?_cons_succ, getElem?_sliceD (Nat.lt_of_succ_lt_succ h)]
    rw [Nat.add_assoc, Nat.add_comm 1]

theorem length_sliceD {α : Type} {d : α} {l : List α} : ∀ {size start : Nat},
    (l.sliceD start size d).length = size
  | 0, _ => rfl
  | _ + 1, _ => by rw [List.sliceD_succ, List.length_cons, length_sliceD]

theorem length_cells (content : Bytes) (position : Nat) : (cells content position).length = 32 :=
  length_sliceD

theorem getElem?_cells {content : Bytes} {position i : Nat} (h : i < 32) :
    (cells content position)[i]? = some (content.getD (32 * position + i) 0) := getElem?_sliceD h

theorem getElem?_getD {α : Type} {d : α} {l : List α} {i : Nat} (h : i < l.length) :
    l[i]? = some (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem ext_of_length {α : Type} {a b : List α} {size : Nat} (ha : a.length = size)
    (hb : b.length = size) (same : ∀ i < size, a[i]? = b[i]?) : a = b := by
  refine List.ext_getElem? fun i => ?_
  rcases Nat.lt_or_ge i size with low | high
  · exact same i low
  · rw [List.getElem?_eq_none (ha.trans_le high), List.getElem?_eq_none (hb.trans_le high)]

/-- The content after a write. -/
def written (content : Bytes) (address : Nat) (bytes : Bytes) : Bytes :=
  content.take address ++ bytes ++ content.drop (address + bytes.length)

theorem getD_written {content bytes : Bytes} {address : Nat}
    (fits : address + bytes.length ≤ content.length) (i : Nat) :
    (written content address bytes).getD i 0 = if address ≤ i ∧ i < address + bytes.length
      then bytes.getD (i - address) 0 else content.getD i 0 := by
  have start : (content.take address).length = address := List.length_take_of_le (by omega)
  unfold written
  rw [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append, start]
  split
  · rw [List.getElem?_append, start]
    split
    · rw [ite_eq_right (by omega), List.getElem?_take, ite_eq_left ‹_›, List.getD_eq_getElem?_getD]
    · rw [ite_eq_left (by omega), List.getD_eq_getElem?_getD]
  · rw [ite_eq_right (by omega), List.getElem?_drop, List.getD_eq_getElem?_getD]
    congr 2
    omega

theorem length_written {content bytes : Bytes} {address : Nat}
    (fits : address + bytes.length ≤ content.length) :
    (written content address bytes).length = content.length := by
  unfold written
  rw [List.length_append, List.length_append, List.length_take_of_le (by omega), List.length_drop]
  omega

section Cells

variable {content bytes : Bytes} {address : Nat}

/-- A leaf that the written bytes do not reach stays. -/
theorem cells_written_other (fits : address + bytes.length ≤ content.length) {position : Nat}
    (apart : position < address / 32 ∨ (address + bytes.length - 1) / 32 < position) :
    cells (written content address bytes) position = cells content position := by
  refine ext_of_length (length_cells _ _) (length_cells _ _) fun i small => ?_
  rw [getElem?_cells small, getElem?_cells small, getD_written fits, ite_eq_right (by omega)]

/-- The first leaf of a write. -/
theorem cells_written_first (fits : address + bytes.length ≤ content.length) :
    (cells content (address / 32)).take (address % 32) ++ bytes.take (32 - address % 32) ++
      (cells content (address / 32)).drop (address % 32 + bytes.length) =
        cells (written content address bytes) (address / 32) := by
  have start : ((cells content (address / 32)).take (address % 32)).length = address % 32 :=
    List.length_take_of_le (by rw [length_cells]; omega)
  have middle : (bytes.take (32 - address % 32)).length = min (32 - address % 32) bytes.length :=
    List.length_take
  refine ext_of_length (size := 32) ?_ (length_cells _ _) fun i small => ?_
  · rw [List.length_append, List.length_append, start, middle, List.length_drop, length_cells]
    omega
  rw [getElem?_cells small, getD_written fits, List.getElem?_append, List.length_append, start,
    middle]
  split
  · rw [List.getElem?_append, start]
    split
    · rw [List.getElem?_take, ite_eq_left ‹_›, getElem?_cells small, ite_eq_right (by omega)]
    · rw [List.getElem?_take, ite_eq_left (by omega), ite_eq_left (by omega),
        getElem?_getD (d := 0) (by omega)]
      congr 2
      omega
  · rw [List.getElem?_drop, ite_eq_right (by omega), getElem?_cells (by omega)]
    congr 2
    omega

/-- The second leaf, if the bytes go past the first. -/
theorem cells_written_last (fits : address + bytes.length ≤ content.length)
    (short : bytes.length ≤ 32) (past : 32 < address % 32 + bytes.length) :
    bytes.drop (32 - address % 32) ++
      (cells content (address / 32 + 1)).drop (address % 32 + bytes.length - 32) =
        cells (written content address bytes) (address / 32 + 1) := by
  refine ext_of_length (size := 32) ?_ (length_cells _ _) fun i small => ?_
  · rw [List.length_append, List.length_drop, List.length_drop, length_cells]
    omega
  rw [getElem?_cells small, getD_written fits, List.getElem?_append, List.length_drop]
  split
  · rw [List.getElem?_drop, ite_eq_left (by omega), getElem?_getD (d := 0) (by omega)]
    congr 2
    omega
  · rw [List.getElem?_drop, ite_eq_right (by omega), getElem?_cells (by omega)]
    congr 2
    omega

theorem getElem?_extract {size i : Nat} (fits : address + size ≤ content.length) :
    (content.extract address (address + size))[i]? =
      if i < size then some (content.getD (address + i) 0) else none := by
  rw [List.extract_eq_take_drop, List.getElem?_take, Nat.add_sub_cancel_left, List.getElem?_drop]
  split
  · exact getElem?_getD (by omega)
  · rfl

theorem length_extract {size : Nat} (fits : address + size ≤ content.length) :
    (content.extract address (address + size)).length = size := by
  rw [List.extract_eq_take_drop, List.length_take, List.length_drop]
  omega

/-- Bytes that lie in one leaf. -/
theorem extract_one {size : Nat} (fits : address + size ≤ content.length)
    (one : address % 32 + size ≤ 32) :
    ((cells content (address / 32)).drop (address % 32)).take size =
      content.extract address (address + size) := by
  refine ext_of_length (size := size) ?_ (length_extract fits) fun i small => ?_
  · rw [List.length_take, List.length_drop, length_cells]
    omega
  rw [getElem?_extract fits, ite_eq_left small, List.getElem?_take, ite_eq_left small,
    List.getElem?_drop, getElem?_cells (by omega)]
  congr 2
  omega

/-- Bytes that lie in two leaves. -/
theorem extract_two {size : Nat} (fits : address + size ≤ content.length) (short : size ≤ 32) :
    ((cells content (address / 32) ++ cells content (address / 32 + 1)).drop (address % 32)).take
      size = content.extract address (address + size) := by
  refine ext_of_length (size := size) ?_ (length_extract fits) fun i small => ?_
  · rw [List.length_take, List.length_drop, List.length_append, length_cells, length_cells]
    omega
  rw [getElem?_extract fits, ite_eq_left small, List.getElem?_take, ite_eq_left small,
    List.getElem?_drop, List.getElem?_append, length_cells]
  split <;>
  · rw [getElem?_cells (by omega)]
    congr 2
    omega

/-- A word of a memory is a leaf. -/
theorem cells_word (aligned : address % 32 = 0) (fits : address + 32 ≤ content.length) :
    cells content (address / 32) = content.extract address (address + 32) := by
  rw [← extract_one fits (by omega), aligned, List.drop_zero, List.take_of_length_le]
  exact (length_cells _ _).le

/-- Zeros after the end change no leaf. -/
theorem cells_zeros (count : Nat) : cells (content ++ List.replicate count 0) = cells content := by
  funext position
  refine ext_of_length (length_cells _ _) (length_cells _ _) fun i small => ?_
  rw [getElem?_cells small, getElem?_cells small, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_append]
  split
  · rfl
  · rw [List.getElem?_replicate, List.getElem?_eq_none (Nat.le_of_not_lt ‹_›)]
    split <;> rfl

end Cells

/-! ## The tree -/

/-- The leaves of the tree over these words. -/
def cellLeaf (words : Nat → Bytes) (position : Nat) : Commitment := leafCommitment (words position)

/-- The root of the tree over these words. -/
def cellTree (words : Nat → Bytes) : Commitment :=
  merkleNode "Memory merkle tree:" (cellLeaf words) memoryHeight 0

/-- The hashes next to the path to one of the words. -/
def cellPath (words : Nat → Bytes) (position : Nat) : List Hash32 :=
  beside "Memory merkle tree:" (cellLeaf words) memoryHeight 0 position

/-- What an honest proof shows of a word. -/
def shownCell (words : Nat → Bytes) (position : Nat) : Commitment :=
  .raw (words position) ++
    merkleProof "Memory merkle tree:" (cellLeaf words) memoryHeight position

theorem shownLeaf_eq (memory : Memory) (position : Nat) :
    memory.shownLeaf position = shownCell (cells memory.content) position := rfl

theorem cellTree_eq (memory : Memory) : merkleNode "Memory merkle tree:" memory.leafCommitment
    memoryHeight 0 = cellTree (cells memory.content) := rfl

/-- The leaves of a memory. -/
theorem leafCommitment_eq (memory : Memory) :
    memory.leafCommitment = cellLeaf (cells memory.content) := rfl

/-- What an honest proof shows of two words. -/
theorem shownTwo_eq (memory after : Memory) (first last : Nat) :
    (memory.shownLeaf first ++ memory.leaf last ++ merkleProof "Memory merkle tree:"
      after.leafCommitment memoryHeight last).bytes = (shownCell (cells memory.content) first).bytes ++
        (.raw (cells memory.content last) ++ merkleProof "Memory merkle tree:"
          (cellLeaf (cells after.content)) memoryHeight last : Commitment).bytes := by
  rw [leafCommitment_eq, shownLeaf_eq, Commitment.bytes_append, Commitment.bytes_append,
    Commitment.bytes_append, List.append_assoc]
  rfl

theorem length_cellTree (words : Nat → Bytes) : (cellTree words).bytes.length = 32 :=
  length_merkleNode (fun _ => Commitment.length_keccak _) _ _

theorem yields_gives {α : Type} {mode : Mode} {value : α} {left : Bytes}
    {read : Option (α × Proof)} : Yields mode value left read ↔
      Gives mode (fun a proof => a = value ∧ (mode.honest → proof.rest = left)) read := by
  cases read <;> rfl

theorem Yields.bind {α β : Type} {mode : Mode} {part : Reading α} {next : α → Reading β} {a : α}
    {b : β} {middle left : Bytes} {proof : Proof} (first : Yields mode a middle (part proof))
    (rest : ∀ proof', (mode.honest → proof'.rest = middle) → Yields mode b left (next a proof'))
    (grows : ∀ a, Reading.Grows (next a)) : Yields mode b left ((part >>= next) proof) :=
  yields_gives.mpr ((yields_gives.mp first).bind (by
    rintro _ proof' ⟨rfl, h⟩
    exact yields_gives.mp (rest proof' h)) grows)

variable {mode : Mode} {words : Nat → Bytes}

/-- The programs read the word that is there, with its path. -/
theorem yields_leaf (lengths : ∀ position, (words position).length = 32) {root : Hash32}
    (same : root.toBytes = (cellTree words).bytes) {proof : Proof} {position : Nat} {left : Bytes}
    (within : ¬ mode.honest → (cellTree words).Within mode.strings)
    (small : position < 2 ^ memoryHeight)
    (honest : mode.honest → proof.rest = (shownCell words position).bytes ++ left) :
    Yields mode (words position, cellPath words position) left
      (Reading.leaf root position proof) := by
  by_cases mine : mode.honest
  · have reads := (Reads.take (lengths position)).bind (text' := _) (next := fun content => do
        let path ← openLeaf "Memory merkle tree:" position (leafCommitment content) root
        return (content, path))
      ((reads_leaf (tag := "Memory merkle tree:") (leaf := cellLeaf words)
        (fun _ => Commitment.length_keccak _) (by decide) small
        (shown := leafCommitment (words position)) rfl (root := root) same).map
          (f := fun path => (words position, path)))
    obtain ⟨proof', ran, rest⟩ := reads proof left (honest mine)
    have ran : Reading.leaf root position proof = _ := ran
    rw [ran]
    exact fun _ => ⟨rfl, fun _ => rest⟩
  · cases ran : Reading.leaf root position proof with
    | none => exact mine
    | some r =>
      obtain ⟨⟨content, path⟩, proof'⟩ := r
      intro fair
      obtain ⟨⟨content', proof1⟩, taken, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨path', proof2⟩, opened, ran⟩ := Option.bind_eq_some_iff.mp ran
      cases ran
      have length : content.length = 32 := by
        unfold Reading.take at taken
        split at taken
        · cases taken
          exact List.length_take_of_le ‹_›
        · cases taken
      obtain ⟨top, folded, equal, among⟩ := openLeaf_eq opened
      have held := fair.within mine among
      have kind : ∀ content : Bytes, content.length = 32 →
          ("Memory leaf:" ++ .raw content : Commitment).bytes.length ≠
            (Chain.asciiBytes "Memory merkle tree:").length + 64 := fun content length => by
        rw [Commitment.length_append, Commitment.bytes_raw, Commitment.bytes_raw, length]
        decide +kernel
      have contentWithin := fold_within folded held
      have leafWithin : ∀ position < 2 ^ memoryHeight, (cellLeaf words position).Within mode.strings :=
        fun position small => by
          have := merkleNode_within (height := 0) (count := memoryHeight) (index := 0)
            (by rw [Nat.zero_add]; exact within mine) position small
          rwa [Nat.mul_zero, Nat.zero_add] at this
      obtain ⟨_, here, eq⟩ := fold_opens (mode.apart mine) (within mine)
        (fun _ => Commitment.length_keccak _) (fun position small =>
          noNode_keccak (mode.apart mine) (leafWithin position small) (kind _ (lengths position)))
        folded held (Commitment.length_keccak _)
        (noNode_keccak (mode.apart mine) contentWithin (kind _ length)) (equal.trans same)
      have content_eq : content = words position :=
        (append_split ((mode.apart mine).open contentWithin (leafWithin position small) here) rfl).2
      exact ⟨by rw [content_eq, eq]; rfl, fun h => absurd h mine⟩

theorem grows_leaf {root : Hash32} {position : Nat} : Reading.Grows (Reading.leaf root position) :=
  .bind .take fun _ => .bind .openLeaf fun _ => .pure

theorem grows_putLeaf {position : Nat} {content : Bytes} {path : List Hash32} :
    Reading.Grows (Reading.putLeaf position content path) :=
  .bind .orRefuse fun _ => .bind .folded fun _ => .bind .note fun _ => .pure

/-- The programs work out the root of the tree with a changed word. -/
theorem gives_putLeaf {changed : Nat → Bytes} {position : Nat} (small : position < 2 ^ memoryHeight)
    (others : ∀ other, other ≠ position → changed other = words other)
    (within : ¬ mode.honest → (cellTree words).Within mode.strings) {proof : Proof} {left : Bytes}
    (rest : mode.honest → proof.rest = left) :
    Gives mode (fun root proof => root = (cellTree changed).digest ∧
        (mode.honest → proof.rest = left) ∧
        (¬ mode.honest → (cellTree changed).Within mode.strings))
      (Reading.putLeaf position (changed position) (cellPath words position) proof) := by
  have others : ∀ other, other ≠ position → cellLeaf changed other = cellLeaf words other :=
    fun other h => congrArg leafCommitment (others other h)
  obtain ⟨top, folded, equal⟩ := fold_update (tag := "Memory merkle tree:") (leaf := cellLeaf words)
    small (fun _ => Commitment.length_keccak _) others (shown := leafCommitment (changed position)) rfl
  have ran : Reading.putLeaf position (changed position) (cellPath words position) proof =
      some (top.digest, { proof with
        folds := proof.folds + (cellPath words position).length
        opened := proof.opened ++ top.hashed }) := by
    change ((Reading.orRefuse (fold "Memory merkle tree:" position
      (leafCommitment (changed position)) (cellPath words position))) >>= fun root => _ :
        Reading Hash32) proof = _
    unfold cellPath
    rw [folded]
    rfl
  rw [ran]
  exact fun fair => ⟨congrArg Bytes.toU256 equal, rest, fun mine =>
    fold_update_within small (fun _ => Commitment.length_keccak _) others (within mine) folded
      (fair.within mine (List.subset_append_right _ _))⟩

/-! ## Reads and writes of a few bytes -/

/-- The programs read the bytes that are there. -/
theorem yields_memory {memory : Memory} {address size : Nat} (some : 1 ≤ size) (short : size ≤ 32)
    (fits : address + size ≤ memory.content.length) (le : memory.content.length ≤ 2 ^ 32)
    (within : (cellTree (cells memory.content)).Within mode.strings) {proof : Proof} {left : Bytes}
    (honest : mode.honest → proof.rest = (memory.shownBytes memory address size).bytes ++ left) :
    Yields mode (memory.content.extract address (address + size)) left
      (Reading.memory (cellTree (cells memory.content)).digest address size proof) := by
  have same := Commitment.toBytes_digest (length_cellTree (cells memory.content))
  have height : 2 ^ memoryHeight = 134217728 := rfl
  unfold Memory.shownBytes at honest
  dsimp only at honest
  rw [ite_eq_right (Nat.not_lt_of_le fits)] at honest
  unfold Reading.memory
  dsimp only
  by_cases one : address / 32 = (address + size - 1) / 32
  · rw [ite_eq_left one] at honest
    refine (yields_leaf (length_cells _) same (fun _ => within) (by omega) honest).bind
      (fun proof' rest => ?_) fun _ => ?_
    · dsimp only
      rw [ite_eq_left one, extract_one fits (by omega)]
      exact fun _ => ⟨rfl, rest⟩
    · rw [ite_eq_left one]
      exact .pure
  · have next : (address + size - 1) / 32 = address / 32 + 1 := by omega
    rw [ite_eq_right one, next] at honest
    refine (yields_leaf (left := (shownCell (cells memory.content) (address / 32 + 1)).bytes ++ left)
      (length_cells _) same (fun _ => within) (by omega) fun mine => ?_).bind
      (fun proof' rest => ?_) fun _ => ?_
    · rw [honest mine, shownTwo_eq, List.append_assoc]
      rfl
    · dsimp only
      rw [ite_eq_right one, next]
      refine (yields_leaf (length_cells _) same (fun _ => within) (by omega) rest).bind
        (fun proof'' rest => ?_) fun _ => .pure
      dsimp only
      rw [extract_two fits short]
      exact fun _ => ⟨rfl, rest⟩
    · rw [ite_eq_right one]
      exact .bind grows_leaf fun _ => .pure

/-- The programs work out the root of the memory after a write. -/
theorem yields_write {memory : Memory} {address : Nat} {bytes : Bytes} (some : 1 ≤ bytes.length)
    (short : bytes.length ≤ 32) (fits : address + bytes.length ≤ memory.content.length)
    (le : memory.content.length ≤ 2 ^ 32)
    (within : (cellTree (cells memory.content)).Within mode.strings) {proof : Proof} {left : Bytes}
    (honest : mode.honest → proof.rest = (memory.shownBytes
      { memory with content := written memory.content address bytes } address bytes.length).bytes ++
        left) :
    Yields mode (cellTree (cells (written memory.content address bytes))).digest left
      (Reading.write (cellTree (cells memory.content)).digest address bytes proof) := by
  have same := Commitment.toBytes_digest (length_cellTree (cells memory.content))
  have height : 2 ^ memoryHeight = 134217728 := rfl
  have away : ∀ other, other ≠ address / 32 → other ≠ (address + bytes.length - 1) / 32 →
      cells (written memory.content address bytes) other = cells memory.content other :=
    fun other h h' => cells_written_other fits (by omega)
  -- The words after the first leaf has been written.
  let between : Nat → Bytes := fun position =>
    if position = address / 32 then cells (written memory.content address bytes) position
    else cells memory.content position
  have first : between (address / 32) = cells (written memory.content address bytes) (address / 32) :=
    ite_eq_left rfl
  have others : ∀ other, other ≠ address / 32 → between other = cells memory.content other :=
    fun other h => ite_eq_right h
  have lengths : ∀ position, (between position).length = 32 := fun position => by
    by_cases h : position = address / 32
    · rw [h, first]
      exact length_cells _ _
    · rw [others _ h]
      exact length_cells _ _
  unfold Memory.shownBytes at honest
  dsimp only at honest
  rw [ite_eq_right (Nat.not_lt_of_le fits)] at honest
  unfold Reading.write
  dsimp only
  by_cases one : address / 32 = (address + bytes.length - 1) / 32
  · rw [ite_eq_left one] at honest
    have whole : between = cells (written memory.content address bytes) := by
      funext position
      by_cases h : position = address / 32
      · rw [h, first]
      · rw [others _ h, away _ h (one ▸ h)]
    refine (yields_leaf (length_cells _) same (fun _ => within) (by omega) honest).bind
      (fun proof' rest => ?_) fun _ => ?_
    · dsimp only
      rw [cells_written_first fits, ← first]
      refine yields_gives.mpr ((gives_putLeaf (by omega) others (fun _ => within) rest).bind
        (fun root proof'' h => ?_) fun _ => ?_)
      · rw [ite_eq_left one]
        exact fun _ => ⟨by rw [h.1, whole], h.2.1⟩
      · rw [ite_eq_left one]
        exact .pure
    · refine .bind grows_putLeaf fun _ => ?_
      rw [ite_eq_left one]
      exact .pure
  · have next : (address + bytes.length - 1) / 32 = address / 32 + 1 := by omega
    rw [ite_eq_right one, next] at honest
    rw [next] at away
    have after : ∀ other, other ≠ address / 32 + 1 →
        cells (written memory.content address bytes) other = between other := fun other h => by
      by_cases h' : other = address / 32
      · rw [h', first]
      · rw [others _ h', away _ h' h]
    refine (yields_leaf (left := (shownCell between (address / 32 + 1)).bytes ++ left)
      (length_cells _) same (fun _ => within) (by omega) fun mine => ?_).bind
      (fun proof' rest => ?_) fun _ => ?_
    · rw [honest mine]
      have proofs := merkleProof_congr (tag := "Memory merkle tree:") (leaf := cellLeaf between)
        (other := cellLeaf (cells (written memory.content address bytes))) (height := memoryHeight)
        (position := address / 32 + 1) fun other h => congrArg leafCommitment (after other h)
      rw [shownTwo_eq, List.append_assoc]
      unfold shownCell
      rw [← proofs, others _ (by omega)]
    · dsimp only
      rw [cells_written_first fits, ← first]
      refine yields_gives.mpr ((gives_putLeaf (by omega) others (fun _ => within) rest).bind
        (fun root proof'' h => ?_) fun _ => ?_)
      · obtain ⟨rfl, rest, within⟩ := h
        rw [ite_eq_right one, next]
        refine yields_gives.mp ((yields_leaf lengths
          (Commitment.toBytes_digest (length_cellTree between)) within (by omega) rest).bind
            (fun proof3 rest => ?_) fun _ => grows_putLeaf)
        dsimp only
        rw [others _ (by omega), cells_written_last fits short (by omega)]
        refine yields_gives.mpr ?_
        have := gives_putLeaf (by omega) after within rest
        cases ran : Reading.putLeaf (address / 32 + 1)
          (cells (written memory.content address bytes) (address / 32 + 1))
          (cellPath between (address / 32 + 1)) proof3 with
        | none =>
          rw [ran] at this
          exact this
        | some r =>
          rw [ran] at this
          exact fun fair => ⟨(this fair).1, (this fair).2.1⟩
      · rw [ite_eq_right one]
        exact .bind grows_leaf fun _ => grows_putLeaf
    · refine .bind grows_putLeaf fun _ => ?_
      rw [ite_eq_right one]
      exact .bind grows_leaf fun _ => grows_putLeaf

end Blanc.Nitro.Check
