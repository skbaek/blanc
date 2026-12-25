import Blanc.Nitro.Check.Follow

/-!
# Reading a leaf of a tree

An honest proof is read as it was written (`Reads`), and in any other proof an opening that is
accepted shows what is there.
-/

namespace Blanc.Nitro.Check

open Jaune

/-! ## Honest bytes -/

/-- From a proof that starts with `text`, the read gives `value` and leaves what comes after
`text`. -/
def Reads {α : Type} (part : Reading α) (text : Bytes) (value : α) : Prop :=
  ∀ proof left, proof.rest = text ++ left →
    ∃ proof', part proof = some (value, proof') ∧ proof'.rest = left

namespace Reads

variable {α β : Type}

theorem pure (value : α) : Reads (pure value) [] value := fun proof _ h => ⟨proof, rfl, h⟩

theorem bind {part : Reading α} {next : α → Reading β} {text text' : Bytes} {a : α} {b : β}
    (first : Reads part text a) (rest : Reads (next a) text' b) :
    Reads (part >>= next) (text ++ text') b := by
  intro proof left h
  rw [List.append_assoc] at h
  obtain ⟨proof', one, h'⟩ := first _ _ h
  obtain ⟨proof'', two, h''⟩ := rest _ _ h'
  refine ⟨proof'', ?_, h''⟩
  change Option.bind (part proof) _ = _
  rw [one]
  exact two

/-- A last part that reads nothing. -/
theorem map {part : Reading α} {text : Bytes} {a : α} (first : Reads part text a) {f : α → β} :
    Reads (do return f (← part)) text (f a) := by
  have := first.bind (next := fun a => Pure.pure (f a)) (pure (f a))
  rwa [List.append_nil] at this

theorem take {text : Bytes} {size : Nat} (length : text.length = size) :
    Reads (Reading.take size) text text := by
  intro proof left h
  subst length
  refine ⟨{ proof with rest := left, taken := proof.taken + text.length }, ?_, rfl⟩
  unfold Reading.take
  rw [ite_eq_left (by rw [h, List.length_append]; exact Nat.le_add_right _ _), h, List.take_left,
    List.drop_left]

theorem number {size value : Nat} (small : value < 256 ^ size) :
    Reads (Reading.number size) (Nitro.number size value).bytes value := by
  have := (take (length_bigEndian size value)).map (f := Bytes.toNat)
  rwa [toNat_bigEndian, Nat.mod_eq_of_lt small] at this

theorem word (hash : Hash32) : Reads Reading.word hash.toBytes hash := by
  have := (take (U256.length_toBytes hash)).map (f := Bytes.toU256)
  rwa [U256.toU256_toBytes] at this

theorem index (value : Index) : Reads Reading.index (Nitro.number 4 value.toNat).bytes value := by
  have := (number (size := 4) value.isLt).map (f := BitVec.ofNat 32)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem require {holds : Prop} [Decidable holds] (h : holds) : Reads (Reading.require holds) [] () := by
  unfold Reading.require
  rw [ite_eq_left h]
  exact pure ()

theorem orRefuse {x : Option α} {a : α} (h : x = some a) : Reads (Reading.orRefuse x) [] a := by
  subst h
  exact pure a

theorem folded (layers : Nat) : Reads (Reading.folded layers) [] () := fun _ _ h => ⟨_, rfl, h⟩

theorem counted (values : Nat) : Reads (Reading.counted values) [] () := fun _ _ h => ⟨_, rfl, h⟩

theorem compare {shown : Commitment} {expected : Bytes} (same : shown.bytes = expected) :
    Reads (Reading.compare shown expected) [] () :=
  (require same).bind (text' := []) fun proof _ h =>
    ⟨{ proof with opened := proof.opened ++ shown.hashed }, rfl, h⟩

theorem type_number_le (type : ValueType) : type.number ≤ 6 := by
  cases type <;> decide

theorem value (value : Value) : Reads Reading.value value.encoding.bytes (raw value) := by
  have type : value.type.number ≤ 6 := type_number_le _
  have byte : (Nitro.number 1 value.type.number).bytes = value.type.byte.bytes := rfl
  rw [Value.encoding, Commitment.bytes_append, ← byte, show (Nitro.number 32 value.content).bytes =
    value.content.toU256.toBytes from bigEndian_word _]
  exact (number (size := 1) (by omega)).bind (text' := _) ((require type).bind (text' := _)
    ((word _).map (f := fun content => RawValue.mk value.type.number.toUInt8 content)))

theorem words : ∀ {parts : List Commitment}, (∀ part ∈ parts, part.bytes.length = 32) →
    Reads (Reading.many Reading.word parts.length) (join parts).bytes (parts.map Commitment.digest)
  | [], _ => pure _
  | part :: parts, lengths => by
    have length := lengths part List.mem_cons_self
    have first := word part.digest
    rw [Commitment.toBytes_digest length] at first
    exact first.bind (text' := _)
      ((words fun part h => lengths part (List.mem_cons_of_mem _ h)).map)

end Reads

/-- The hashes next to a path are those that a proof lists. -/
theorem beside_eq {tag : String} {leaf : Nat → Commitment} {index : Nat} : ∀ count layer,
    beside tag leaf count layer (index / 2 ^ layer) =
      ((List.range' layer count).map (merkleSibling tag leaf index)).map Commitment.digest
  | 0, _ => rfl
  | count + 1, layer => by
    rw [beside, Nat.div_div_eq_div_mul, ← Nat.pow_succ, beside_eq count (layer + 1), List.range'_succ,
      List.map_cons, List.map_cons]
    rfl

theorem reads_path {tag : String} {leaf : Nat → Commitment} {height index : Nat}
    (lengths : ∀ index, (leaf index).bytes.length = 32) (low : height < 256) :
    Reads Reading.path (merkleProof tag leaf height index).bytes (beside tag leaf height 0 index) := by
  have eq := beside_eq (tag := tag) (leaf := leaf) (index := index) height 0
  rw [Nat.pow_zero, Nat.div_one, ← List.range_eq_range'] at eq
  rw [eq]
  refine (Reads.number (size := 1) (value := height) low).bind (text' := _) ?_
  have := Reads.words (parts := (List.range height).map (merkleSibling tag leaf index))
    fun part h => by
      obtain ⟨layer, -, rfl⟩ := List.mem_map.mp h
      exact length_merkleNode lengths _ _
  rwa [List.length_map, List.length_range] at this

/-- The proof of a leaf is read as it was written. -/
theorem reads_leaf {tag : String} {leaf : Nat → Commitment} {height index : Nat}
    (lengths : ∀ index, (leaf index).bytes.length = 32) (low : height < 256)
    (small : index < 2 ^ height) {shown : Commitment} (here : shown.bytes = (leaf index).bytes)
    {root : Hash32} (same : root.toBytes = (merkleNode tag leaf height 0).bytes) :
    Reads (openLeaf tag index shown root) (merkleProof tag leaf height index).bytes
      (beside tag leaf height 0 index) := by
  obtain ⟨top, folded, equal⟩ := fold_update (tag := tag) (other := leaf) small lengths
    (fun _ _ => rfl) here
  have := (reads_path (tag := tag) (index := index) lengths low).bind (text' := [])
    (next := fun path => do
      let shown ← Reading.orRefuse (fold tag index shown path)
      Reading.folded path.length
      Reading.compare shown root.toBytes
      return path) ((Reads.orRefuse folded).bind (text' := []) ((Reads.folded _).bind (text' := [])
      ((Reads.compare (equal.trans same.symm)).bind (text' := []) (next := fun _ => pure (beside tag leaf height 0 index)) (.pure _))))
  rwa [List.append_nil] at this

/-! ## Any bytes -/

/-- What an accepted opening has compared. -/
theorem openLeaf_eq {tag : String} {index : Nat} {shown : Commitment} {root : Hash32}
    {proof proof' : Proof} {path : List Hash32}
    (ran : openLeaf tag index shown root proof = some (path, proof')) :
    ∃ top, fold tag index shown path = some top ∧ top.bytes = root.toBytes ∧
      top.hashed ⊆ proof'.opened := by
  obtain ⟨⟨path', proof1⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨top, proof2⟩, folded, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, proof3⟩, compared, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  have folded : fold tag index shown path = some top := by
    cases h : fold tag index shown path with
    | none =>
      rw [h] at folded
      cases folded
    | some top' =>
      rw [h] at folded
      cases folded
      rfl
  obtain ⟨⟨_, proof4⟩, required, noted⟩ := Option.bind_eq_some_iff.mp compared
  cases noted
  refine ⟨top, folded, ?_, List.subset_append_right _ _⟩
  unfold Reading.require at required
  split at required
  · assumption
  · cases required

theorem Mode.Fair.within {mode : Mode} {proof : Proof} (fair : mode.Fair proof) (no : ¬ mode.honest)
    {shown : Commitment} (among : shown.hashed ⊆ proof.opened) : shown.Within mode.strings :=
  fun _ h => (fair no).opened _ (among h)

/-- An opening in the tree over a list shows an item of the list. The lengths tell a leaf from an
inner node. -/
theorem opened_item {strings : Bytes → Prop} (apart : NoCollision strings)
    (clear : NoZero strings) {tag : String} {items : List Commitment}
    (kinds : ∀ item ∈ items, ∃ content, item = .keccak content ∧
      content.bytes.length ≠ (Chain.asciiBytes tag).length + 64)
    (tree : (merkleRoot tag items).Within strings) {content top : Commitment} {index : Nat}
    {path : List Hash32} (folded : fold tag index content.keccak path = some top)
    (within : top.Within strings) (same : top.bytes = (merkleRoot tag items).bytes)
    (kind : content.bytes.length ≠ (Chain.asciiBytes tag).length + 64)
    (nodeTag : tag ∈ zeroTags) (leaf : ZeroInput content.bytes) :
    ∃ item, items[index]? = some item ∧ content.keccak.bytes = item.bytes ∧
      content.keccak.Within strings ∧ item.Within strings ∧
      path = beside tag (leafAt items) (Nat.clog 2 items.length) 0 index := by
  have lengths : ∀ item ∈ items, item.bytes.length = 32 := fun item h => by
    obtain ⟨content, rfl, -⟩ := kinds item h
    exact Commitment.length_keccak _
  have leafWithin : ∀ index < 2 ^ Nat.clog 2 items.length, (leafAt items index).Within strings :=
    fun index small => by
      have := merkleNode_within (height := 0) (count := Nat.clog 2 items.length) (index := 0)
        (by rwa [Nat.zero_add]) index small
      rwa [Nat.mul_zero, Nat.zero_add] at this
  have contentWithin := fold_within folded within
  obtain ⟨small, here, eq⟩ := fold_opens apart tree (length_leafAt lengths) (fun index _ => by
    cases h : items[index]? with
    | none =>
      have : leafAt items index = zeroHash := by
        rw [leafAt, List.getD_eq_getElem?_getD, h]
        rfl
      rw [this]
      exact noNode_zeroHash clear nodeTag
    | some item =>
      have eq : leafAt items index = item := by
        rw [leafAt, List.getD_eq_getElem?_getD, h]
        rfl
      obtain ⟨content, same, kind⟩ := kinds item (List.mem_of_getElem? h)
      have small : index < 2 ^ Nat.clog 2 items.length :=
        lt_pow_clog (List.getElem?_eq_some_iff.mp h).1
      have := leafWithin index small
      rw [eq, same] at this
      rw [eq, same]
      exact noNode_keccak apart this kind) folded within (Commitment.length_keccak _)
      (noNode_keccak apart contentWithin kind) same
  cases h : items[index]? with
  | none =>
    have none : leafAt items index = zeroHash := by
      rw [leafAt, List.getD_eq_getElem?_getD, h]
      rfl
    rw [none] at here
    exact absurd (here.trans zeroHash_bytes) (clear.ne_zero contentWithin leaf)
  | some item =>
    have eq' : leafAt items index = item := by
      rw [leafAt, List.getD_eq_getElem?_getD, h]
      rfl
    have := leafWithin index small
    rw [eq'] at this here
    exact ⟨item, rfl, here, contentWithin, this, eq⟩

theorem ne_none {α : Type} {x : Option α} {a : α} (h : x = some a) : x.isSome := by
  rw [h]
  rfl

/-! ## Variables -/

theorem length_value (value : RawValue) : ("Value:" ++ value.encoding : Commitment).bytes.length = 39 := by
  have : (Chain.asciiBytes "Value:").length = 6 := by decide +kernel
  rw [Commitment.length_append, RawValue.encoding, Commitment.length_append, length_word]
  exact congrArg (· + 33) this

theorem value_kinds (values : List Value) : ∀ item ∈ values.map Value.commitment, ∃ content,
    item = .keccak content ∧
      content.bytes.length ≠ (Chain.asciiBytes "Value merkle tree:").length + 64 := by
  intro item h
  obtain ⟨value, -, rfl⟩ := List.mem_map.mp h
  refine ⟨_, rfl, ?_⟩
  rw [Commitment.length_append, ← raw_encoding, ← Commitment.length_append, length_value]
  decide +kernel

/-- The hashes next to the path to a variable. -/
def variablePath (values : List Value) (index : Nat) : List Hash32 :=
  beside "Value merkle tree:" (leafAt (values.map Value.commitment)) (Nat.clog 2 values.length) 0 index

/-- The programs read the variable that is there, with its path. -/
theorem yields_variable {mode : Mode} {values : List Value} {root : Hash32} {index : Nat}
    {value : Value} (within : (variablesRoot values).Within mode.strings)
    (same : root.toBytes = (variablesRoot values).bytes) (here : values[index]? = some value)
    (few : mode.honest → values.length < 2 ^ 32) {proof : Proof} {left : Bytes}
    (honest : mode.honest → proof.rest = (shownVariable values index).bytes ++ left) :
    Yields mode (raw value, variablePath values index) left (Reading.variable root index proof) := by
  have lengths : ∀ item ∈ values.map Value.commitment, item.bytes.length = 32 :=
    length_map_commitment fun _ => Commitment.length_keccak _
  by_cases mine : mode.honest
  · have start := honest mine
    rw [shownVariable, here] at start
    have eq : leafAt (values.map Value.commitment) index = value.commitment := by
      rw [leafAt, List.getD_eq_getElem?_getD, List.getElem?_map, here]
      rfl
    have low : Nat.clog 2 values.length < 256 := by
      have := Nat.clog_le_of_le_pow (b := 2) (few mine).le
      omega
    have small := lt_pow_clog (List.getElem?_eq_some_iff.mp here).1
    have reads := (Reads.value value).bind (text' := _) (next := fun old => do
        let path ← openLeaf "Value merkle tree:" index old.commitment root
        return (old, path))
      ((reads_leaf (tag := "Value merkle tree:") (length_leafAt lengths) low small
        (shown := (raw value).commitment) (by rw [eq]; exact raw_commitment value)
        (root := root) (by rw [same, variablesRoot, merkleRoot, List.length_map])).map
          (f := fun path => (raw value, path)))
    obtain ⟨proof', ran, rest⟩ := reads proof left (by
      rw [start]
      unfold listProof
      rw [List.length_map]
      show (value.encoding.bytes ++ [] ++ _) ++ _ = _
      rw [List.append_nil])
    have ran : Reading.variable root index proof = _ := ran
    rw [ran]
    exact fun _ => ⟨rfl, fun _ => rest⟩
  · cases ran : Reading.variable root index proof with
    | none => exact mine
    | some r =>
      obtain ⟨⟨old, path⟩, proof'⟩ := r
      intro fair
      obtain ⟨⟨old', proof1⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨path', proof2⟩, opened, ran⟩ := Option.bind_eq_some_iff.mp ran
      cases ran
      obtain ⟨top, folded, equal, among⟩ := openLeaf_eq opened
      obtain ⟨item, found, bytes, held, held', eq⟩ := opened_item (mode.apart mine) (mode.clear mine)
        (value_kinds values) within folded (fair.within mine among) (equal.trans same)
        (by rw [length_value]; decide +kernel)
        (by decide) (.tagged (tag := "Value:") (by decide))
      rw [List.getElem?_map, here] at found
      cases found
      refine ⟨?_, fun h => absurd h mine⟩
      rw [raw_of_commitment (mode.apart mine) held held' bytes, eq, List.length_map]
      rfl

/-- The root after a variable has changed is that of the changed list. -/
theorem variableRoot_eq {values : List Value} {index : Nat} (small : index < values.length)
    (new : Value) : ∃ root, variableRoot index (raw new) (variablePath values index) = some root ∧
      root.toBytes = (variablesRoot (values.set index new)).bytes := by
  have lengths : ∀ item ∈ values.map Value.commitment, item.bytes.length = 32 :=
    length_map_commitment fun _ => Commitment.length_keccak _
  have lengths' : ∀ item ∈ (values.set index new).map Value.commitment, item.bytes.length = 32 :=
    length_map_commitment fun _ => Commitment.length_keccak _
  obtain ⟨top, folded, equal⟩ := fold_update (tag := "Value merkle tree:")
    (leaf := leafAt (values.map Value.commitment))
    (other := leafAt ((values.set index new).map Value.commitment)) (lt_pow_clog small)
    (length_leafAt lengths) (fun position other => by
      rw [List.map_set]
      exact leafAt_set position other) (shown := (raw new).commitment) (by
      rw [leafAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set_self small]
      exact raw_commitment new)
  refine ⟨top.digest, by rw [variableRoot, variablePath, folded]; rfl, ?_⟩
  have root : (variablesRoot (values.set index new)) = merkleNode "Value merkle tree:"
      (leafAt ((values.set index new).map Value.commitment)) (Nat.clog 2 values.length) 0 := by
    rw [variablesRoot, merkleRoot, List.length_map, List.length_set]
  rw [root, ← equal]
  exact Commitment.toBytes_digest (equal ▸ length_merkleNode (length_leafAt lengths') _ _)

end Blanc.Nitro.Check
