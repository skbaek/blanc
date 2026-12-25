import Blanc.Nitro.Check.Control
import Blanc.Nitro.Check.Modules

/-!
# Calling a function through a table
-/

namespace Blanc.Nitro.Check

open Jaune

variable {strings : Bytes → Prop} {mode : Mode} {context : Context} {supply : Supply}
  {blobProof : Bytes} {state : Running} {module : Module}

/-! ## The strings of the parts -/

/-- The strings of an item of a list are among those of the tree over it. -/
theorem item_within {tag : String} {items : List Commitment} {index : Nat} {item : Commitment}
    (tree : (merkleRoot tag items).Within strings) (here : items[index]? = some item) :
    item.Within strings := by
  have := merkleNode_within (height := 0) (count := Nat.clog 2 items.length) (index := 0)
    (by rwa [Nat.zero_add]) index (lt_pow_clog (List.getElem?_eq_some_iff.mp here).1)
  rw [Nat.mul_zero, Nat.zero_add] at this
  have eq : leafAt items index = item := by
    rw [leafAt, List.getD_eq_getElem?_getD, here]
    rfl
  exact eq ▸ this

theorem join_within {part : Commitment} : ∀ {parts : List Commitment},
    (join parts).Within strings → part ∈ parts → part.Within strings
  | _ :: _, h, there => (List.mem_cons.mp there).elim (fun eq => eq ▸ h.left)
      fun there => join_within h.right there

/-- The strings of the argument of an instruction are among those of the module it is in. -/
theorem argument_within (h : module.commitment.Within strings) {code : Function}
    (inModule : code ∈ module.functions) {instruction : Instruction} (inCode : instruction ∈ code) :
    instruction.argument.Within strings := by
  obtain ⟨function, here⟩ := List.mem_iff_getElem?.mp inModule
  have codeWithin := item_within (item := code.commitment) h.content.right.left.left.right
    (by rw [List.getElem?_map, here]; rfl)
  obtain ⟨index, small, found⟩ := List.mem_iff_getElem.mp inCode
  have chunkWithin := item_within (index := index / chunkSize)
    (item := code.chunkCommitment (index / chunkSize)) codeWithin.content.right (by
      unfold Function.chunks
      rw [List.getElem?_map, List.getElem?_range (by unfold chunkSize; omega)]
      rfl)
  refine (join_within chunkWithin.content.right.right
    (List.mem_map.mpr ⟨instruction, ?_, rfl⟩)).right
  refine List.mem_iff_getElem?.mpr ⟨index % chunkSize, ?_⟩
  rw [List.getElem?_take, ite_eq_left (Nat.mod_lt _ (by decide)), List.getElem?_drop,
    Nat.div_add_mod, List.getElem?_eq_getElem small, found]

/-! ## The table -/

/-- A number that has been read fits in its bytes. -/
theorem number_small {size value : Nat} {proof proof' : Proof}
    (ran : Reading.number size proof = some (value, proof')) : value < 256 ^ size := by
  obtain ⟨⟨bytes, proof1⟩, taken, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  unfold Reading.take at taken
  split at taken <;> cases taken
  have := Bytes.toNat_lt (proof.rest.take size)
  rwa [List.length_take_of_le ‹_›] at this

theorem take_length {size : Nat} {bytes : Bytes} {proof proof' : Proof}
    (ran : Reading.take size proof = some (bytes, proof')) : bytes.length = size := by
  unfold Reading.take at ran
  split at ran <;> cases ran
  exact List.length_take_of_le ‹_›

/-- The root of the entries of a table. -/
def entriesRoot (table : Table) : Commitment :=
  merkleRoot "Table element merkle tree:" (table.elements.map TableElement.commitment)

theorem length_entriesRoot (table : Table) : (entriesRoot table).bytes.length = 32 :=
  length_merkleRoot (length_map_commitment fun _ => Commitment.length_keccak _)

theorem length_tableTag : (Commitment.raw (Chain.asciiBytes "Table:")).bytes.length = 6 := by
  decide +kernel

theorem length_tableTree : (Chain.asciiBytes "Table merkle tree:").length = 18 := by decide +kernel

theorem length_entryTag : (Commitment.raw (Chain.asciiBytes "Table element:")).bytes.length = 14 := by
  decide +kernel

theorem length_entryTree : (Chain.asciiBytes "Table element merkle tree:").length = 26 := by
  decide +kernel

theorem table_kinds (tables : List Table) : ∀ item ∈ tables.map Table.commitment, ∃ content,
    item = .keccak content ∧
      content.bytes.length ≠ (Chain.asciiBytes "Table merkle tree:").length + 64 := by
  intro item h
  obtain ⟨table, -, rfl⟩ := List.mem_map.mp h
  refine ⟨_, rfl, ?_⟩
  have root := length_entriesRoot table
  unfold entriesRoot at root
  have byte : table.type.byte.bytes.length = 1 := rfl
  unfold Table.encoding
  simp only [Commitment.length_append, length_number, root, byte, length_tableTag, length_tableTree]
  decide

/-- The programs read the table that the instruction names, and the type that it asks for. -/
theorem yields_table {tables : List Table} {number : Index} {type : FunctionType} {table : Table}
    {root argument : Hash32} (within : (merkleRoot "Table merkle tree:"
      (tables.map Table.commitment)).Within mode.strings)
    (same : root.toBytes = (merkleRoot "Table merkle tree:" (tables.map Table.commitment)).bytes)
    (here : tables[number.toNat]? = some table)
    (known : (Instruction.call_indirect number type).argument.Within mode.strings)
    (asked : argument.toBytes = (Instruction.call_indirect number type).argument.bytes)
    (few : mode.honest → tables.length < 2 ^ 32) (size : table.elements.length < 2 ^ 32)
    {proof : Proof} {left : Bytes}
    (honest : mode.honest → proof.rest = (Nitro.number 8 number.toNat ++ type.commitment ++
      table.encoding ++ listProof "Table merkle tree:" (tables.map Table.commitment)
        number.toNat).bytes ++ left) :
    Yields mode (type.commitment.digest, table.elements.length, (entriesRoot table).digest) left
      (Reading.table argument root proof) := by
  have lengths : ∀ item ∈ tables.map Table.commitment, item.bytes.length = 32 :=
    length_map_commitment fun _ => Commitment.length_keccak _
  have small : number.toNat < 256 ^ 8 := Nat.lt_of_lt_of_le number.isLt (by decide)
  have size : table.elements.length < 256 ^ 8 := Nat.lt_of_lt_of_le size (by decide)
  by_cases mine : mode.honest
  · have eq : leafAt (tables.map Table.commitment) number.toNat = table.commitment := by
      rw [leafAt, List.getD_eq_getElem?_getD, List.getElem?_map, here]
      rfl
    have low : Nat.clog 2 tables.length < 256 := by
      have := Nat.clog_le_of_le_pow (b := 2) (few mine).le
      omega
    obtain ⟨top, folded, equal⟩ := fold_update (tag := "Table merkle tree:")
      (other := leafAt (tables.map Table.commitment))
      (lt_pow_clog (List.getElem?_eq_some_iff.mp here).1) (length_leafAt lengths) (fun _ _ => rfl)
      (shown := .keccak ("Table:" ++ (.raw table.type.byte.bytes ++
        Nitro.number 8 table.elements.length ++ word (entriesRoot table).digest))) (by
        rw [eq]
        exact keccak_congr (append_congr rfl (append_congr rfl
          (Commitment.toBytes_digest (length_entriesRoot table)))))
    have reads : Reads (Reading.table argument root) (Nitro.number 8 number.toNat ++
        type.commitment ++ table.encoding ++ listProof "Table merkle tree:"
          (tables.map Table.commitment) number.toNat).bytes
          (type.commitment.digest, table.elements.length, (entriesRoot table).digest) := by
      refine Reads.cast (part := Reading.table argument root) ((Reads.number small).bind
        ((Reads.hash (commitment := type.commitment) (Commitment.length_keccak _)).bind
        ((Reads.take (text := table.type.byte.bytes) rfl).bind ((Reads.number size).bind
        ((Reads.hash (length_entriesRoot table)).bind
        ((reads_path (tag := "Table merkle tree:") (index := number.toNat) (length_leafAt lengths)
          low).bind ((Reads.compare (.trans (keccak_congr (append_congr rfl ?_)) asked.symm)).bind
        ((Reads.orRefuse folded).bind ((Reads.folded _).bind ((Reads.compare (equal.trans (by
          rw [same, merkleRoot, List.length_map]))).bind (.pure _))))))))))) ?_
      · exact Commitment.toBytes_digest (Commitment.length_keccak _)
      · unfold listProof Table.encoding entriesRoot
        rw [List.length_map]
        simp only [Commitment.bytes_append, List.append_assoc, List.append_nil]
    obtain ⟨proof', ran, rest⟩ := reads proof left (honest mine)
    rw [ran]
    exact fun _ => ⟨rfl, fun _ => rest⟩
  · cases ran : Reading.table argument root proof with
    | none => exact mine
    | some r =>
      obtain ⟨read, proof'⟩ := r
      intro fair
      refine ⟨?_, fun h => absurd h mine⟩
      obtain ⟨⟨table', proof1⟩, tableRead, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨type', proof2⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨kind, proof3⟩, kindRead, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨size', proof4⟩, sizeRead, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨elements, proof5⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨path, proof6⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨_, proof7⟩, compared, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨top, proof8⟩, folded, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨_, proof10⟩, compared', ran⟩ := Option.bind_eq_some_iff.mp ran
      cases ran
      have apart := mode.apart mine
      obtain ⟨equal', among'⟩ := compare_eq compared'
      have named := compare_eq compared
      have grown := (((Reading.Grows.orRefuse _ _ _ folded).trans
        (Reading.Grows.folded (layers := path.length) _ _ _ rfl)).trans
          (Reading.Grows.compare _ _ _ compared')).opened
      obtain ⟨folded, -⟩ := orRefuse_eq folded
      have whole := (append_split (apart.open (fair.within mine fun _ h => grown (named.2 h)) known
        (named.1.trans asked)) (by
          simp only [Commitment.length_append, length_number])).imp_right id
      obtain ⟨front, typeSame⟩ := whole
      cases bigEndian_inj (number_small tableRead) small (append_split front rfl).2
      have kindLength : (Commitment.raw kind).bytes.length = 1 := take_length kindRead
      obtain ⟨item, found, bytes, held, held', -⟩ := opened_item apart (mode.clear mine)
        (table_kinds tables) within folded (fair.within mine among') (equal'.trans same) (by
          simp only [Commitment.length_append, length_number, length_word, kindLength,
            length_tableTag, length_tableTree]
          decide) (by decide) (.tagged (tag := "Table:") (by decide))
      rw [List.getElem?_map, here] at found
      cases found
      have parts := (append_split (apart.open held held' bytes) rfl).2
      obtain ⟨parts, elementsSame⟩ := append_split' parts
        ((length_word _).trans (length_entriesRoot table).symm)
      have sizeSame := (append_split parts kindLength).2
      cases bigEndian_inj (number_small sizeRead) size sizeSame
      rw [← digest_word type', ← digest_word elements]
      exact Prod.ext (congrArg Bytes.toU256 typeSame)
        (Prod.ext rfl (congrArg Bytes.toU256 elementsSame))

/-! ## The entry -/

theorem entry_kinds (table : Table) : ∀ item ∈ table.elements.map TableElement.commitment,
    ∃ content, item = .keccak content ∧
      content.bytes.length ≠ (Chain.asciiBytes "Table element merkle tree:").length + 64 := by
  intro item h
  obtain ⟨element, -, rfl⟩ := List.mem_map.mp h
  refine ⟨_, rfl, ?_⟩
  have type : element.type.commitment.bytes.length = 32 := Commitment.length_keccak _
  have value : element.value.commitment.bytes.length = 32 := Commitment.length_keccak _
  simp only [Commitment.length_append, type, value, length_entryTag, length_entryTree]
  decide

/-- The programs read the entry of the table. -/
theorem yields_element {table : Table} {index : Nat} {element : TableElement} {root : Hash32}
    (within : (entriesRoot table).Within mode.strings)
    (same : root.toBytes = (entriesRoot table).bytes)
    (here : table.elements[index]? = some element) (few : table.elements.length < 2 ^ 32)
    {proof : Proof} {left : Bytes}
    (honest : mode.honest → proof.rest = (element.type.commitment ++ element.value.encoding ++
      listProof "Table element merkle tree:" (table.elements.map TableElement.commitment)
        index).bytes ++ left) :
    Yields mode (element.type.commitment.digest, raw element.value) left
      (Reading.element root index proof) := by
  have lengths : ∀ item ∈ table.elements.map TableElement.commitment, item.bytes.length = 32 :=
    length_map_commitment fun _ => Commitment.length_keccak _
  have typeLength : element.type.commitment.bytes.length = 32 := Commitment.length_keccak _
  by_cases mine : mode.honest
  · have eq : leafAt (table.elements.map TableElement.commitment) index = element.commitment := by
      rw [leafAt, List.getD_eq_getElem?_getD, List.getElem?_map, here]
      rfl
    have low : Nat.clog 2 table.elements.length < 256 := by
      have := Nat.clog_le_of_le_pow (b := 2) few.le
      omega
    have reads : Reads (Reading.element root index) (element.type.commitment ++
        element.value.encoding ++ listProof "Table element merkle tree:"
          (table.elements.map TableElement.commitment) index).bytes
          (element.type.commitment.digest, raw element.value) := by
      refine Reads.cast (part := Reading.element root index) ((Reads.hash typeLength).bind
        ((Reads.value element.value).bind ((reads_leaf (tag := "Table element merkle tree:")
          (length_leafAt lengths) low (lt_pow_clog (List.getElem?_eq_some_iff.mp here).1) ?_
          (root := root) ?_).bind (.pure _)))) ?_
      · rw [eq]
        exact keccak_congr (append_congr (append_congr rfl (Commitment.toBytes_digest typeLength))
          (raw_commitment _))
      · rw [same, entriesRoot, merkleRoot, List.length_map]
      · unfold listProof
        rw [List.length_map]
        simp only [Commitment.bytes_append, List.append_assoc, List.append_nil]
    obtain ⟨proof', ran, rest⟩ := reads proof left (honest mine)
    rw [ran]
    exact fun _ => ⟨rfl, fun _ => rest⟩
  · cases ran : Reading.element root index proof with
    | none => exact mine
    | some r =>
      obtain ⟨read, proof'⟩ := r
      intro fair
      refine ⟨?_, fun h => absurd h mine⟩
      obtain ⟨⟨type, proof1⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨value, proof2⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨path, proof3⟩, opened, ran⟩ := Option.bind_eq_some_iff.mp ran
      cases ran
      have apart := mode.apart mine
      obtain ⟨top, folded, equal, among⟩ := openLeaf_eq opened
      have valueLength : value.commitment.bytes.length = 32 := Commitment.length_keccak _
      obtain ⟨item, found, bytes, held, held', -⟩ := opened_item apart (mode.clear mine)
        (entry_kinds table) within folded (fair.within mine among) (equal.trans same) (by
          simp only [Commitment.length_append, length_word, valueLength, length_entryTag,
            length_entryTree]
          decide) (by decide) (.pair (tag := "Table element:") (by decide))
      rw [List.getElem?_map, here] at found
      cases found
      obtain ⟨front, valueSame⟩ := append_split' (apart.open held held' bytes)
        (valueLength.trans (Commitment.length_keccak _).symm)
      rw [← digest_word type]
      exact Prod.ext (congrArg Bytes.toU256 (append_split front rfl).2)
        (raw_of_commitment apart held.content.right held'.content.right valueSame)

/-! ## The types -/

theorem length_types : ∀ types : List ValueType,
    (join (types.map ValueType.byte)).bytes.length = types.length
  | [] => rfl
  | _ :: types => congrArg Nat.succ (length_types types)

theorem types_inj : ∀ {a b : List ValueType}, a.length = b.length →
    (join (a.map ValueType.byte)).bytes = (join (b.map ValueType.byte)).bytes → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, length, _ => nomatch length
  | _ :: _, [], length, _ => nomatch length
  | _ :: _, _ :: _, length, same => by
    obtain ⟨one, two⟩ := append_split same rfl
    rw [type_number_inj (List.cons.inj one).1, types_inj (Nat.succ.inj length) two]

/-- Function types with the same hash are the same. The strings are those of the machine itself, so
this holds for an honest proof too. -/
theorem functionType_inj (apart : NoCollision (fun string => strings string ∧ TypeString string))
    {a b : FunctionType}
    (h : a.commitment.Within strings) (h' : b.commitment.Within strings) (fits : a.WellFormed)
    (fits' : b.WellFormed) (same : a.commitment.bytes = b.commitment.bytes) : a = b := by
  have number_eq : ∀ {m n : Nat}, m < 2 ^ 32 → n < 2 ^ 32 →
      (Nitro.number 32 m).bytes = (Nitro.number 32 n).bytes → m = n := fun hm hn =>
    bigEndian_inj (Nat.lt_of_lt_of_le hm (by decide)) (Nat.lt_of_lt_of_le hn (by decide))
  have h : a.commitment.Within (fun string => strings string ∧ TypeString string) :=
    fun _ mem => ⟨h _ mem, a, mem⟩
  have h' : b.commitment.Within (fun string => strings string ∧ TypeString string) :=
    fun _ mem => ⟨h' _ mem, b, mem⟩
  unfold FunctionType.commitment at h h' same
  have whole := apart.open h h' same
  simp only [Commitment.bytes_append, List.append_assoc] at whole
  obtain ⟨count, rest⟩ := List.append_inj (List.append_cancel_left whole)
    ((length_number _ _).trans (length_number _ _).symm)
  have inputs := number_eq fits.1 fits'.1 count
  obtain ⟨one, rest⟩ := List.append_inj rest
    ((length_types _).trans (inputs.trans (length_types _).symm))
  obtain ⟨count, two⟩ := List.append_inj rest ((length_number _ _).trans (length_number _ _).symm)
  have outputs := number_eq fits.2 fits'.2 count
  obtain ⟨inputs1, outputs1⟩ := a
  obtain ⟨inputs2, outputs2⟩ := b
  cases types_inj inputs one
  cases types_inj outputs two
  rfl

/-! ## The function that is called -/

/-- The programs find the function in the table of a module, and the rule does. `call` and `call'`
are what they do with it. -/
theorem follows_entry {α β : Type} {count : Nat} {number index : Index} {type : FunctionType}
    {root argument : Hash32} {call : Index → Run α} {call' : Index → Execution β}
    {good : α → β → Shown → Running → Prop} (within : module.commitment.Within mode.own)
    (formed : module.WellFormed) (few : mode.honest → module.tables.length < 2 ^ 32)
    (known : (Instruction.call_indirect number type).argument.Within mode.own)
    (typeFormed : type.WellFormed)
    (same : root.toBytes = (merkleRoot "Table merkle tree:"
      (module.tables.map Table.commitment)).bytes)
    (asked : argument.toBytes = (Instruction.call_indirect number type).argument.bytes)
    (rest : ∀ function, Follows mode (Popped mode state [] count) (call function) (call' function)
      good) (grows : ∀ function, Run.Grows (call function)) :
    Follows mode (Popped mode state (shownEntry module number.toNat index.toNat type).bytes count)
      ((do
        let (wanted, size, elements) ← read (.table argument root)
        if size ≤ index.toNat then trap
        let (type, value) ← read (.element elements index.toNat)
        if type ≠ wanted ∨ value.type = 4 then trap
        require (value.type = 5)
        near value.content : Run Index) >>= call)
      (do
        let table ← Execution.orInvalid module.tables[number.toNat]?
        let element ← Execution.orFail table.elements[index.toNat]?
        if element.type ≠ type then Execution.fail
        match element.value with
        | .funcRef function => call' function
        | .refNull => Execution.fail
        | _ => Execution.invalid) good := by
  refine .orInvalid fun table there => ?_
  have tableFormed := formed.tables _ (List.mem_of_getElem? there)
  have tablesWithin := within.content.right.left.left.left.right
  rw [bind_assoc]
  have shown : (shownEntry module number.toNat index.toNat type).bytes =
      (Nitro.number 8 number.toNat ++ type.commitment ++ table.encoding ++
        listProof "Table merkle tree:" (module.tables.map Table.commitment) number.toNat).bytes ++
      (match table.elements[index.toNat]? with
        | none => Commitment.raw []
        | some element => element.type.commitment ++ element.value.encoding ++
          listProof "Table element merkle tree:" (table.elements.map TableElement.commitment)
            index.toNat).bytes := by
    unfold shownEntry
    rw [there]
    rfl
  rw [shown]
  refine (follows_read (fact := fun _ => True) _ (fun proof honest =>
    yields_table (tablesWithin.mono mode.own_le) same there (known.mono mode.own_le) asked few
      tableFormed.1 honest) ?_ fun _ => ?_).weaken (fun _ _ h => ⟨h, trivial⟩) fun _ _ _ _ h => h
  · dsimp only
    refine Follows.weaken (before := Popped mode state _ count) ?_ (fun _ _ h => h.1)
      fun _ _ _ _ h => h
    cases found : table.elements[index.toNat]? with
    | none =>
      rw [ite_eq_left (List.getElem?_eq_none_iff.mp found)]
      exact .fail fun _ _ h => h.stands.view
    | some element =>
      have mem := List.mem_of_getElem? found
      rw [ite_eq_right (Nat.not_le_of_lt (List.getElem?_eq_some_iff.mp found).1), bind_assoc]
      have rootWithin : (entriesRoot table).Within mode.own :=
        (item_within tablesWithin (by rw [List.getElem?_map, there]; rfl)).content.right.right
      have elementWithin := item_within (item := element.commitment) rootWithin
        (by rw [List.getElem?_map, found]; rfl)
      have types : element.type.commitment.digest = type.commitment.digest ↔ element.type = type :=
        ⟨fun same => functionType_inj mode.own_apart elementWithin.content.left.right
            known.content.right (tableFormed.2 _ mem) typeFormed (by
              rw [← Commitment.toBytes_digest (a := element.type.commitment)
                (Commitment.length_keccak _), same]
              exact Commitment.toBytes_digest (Commitment.length_keccak _)),
          fun same => same ▸ rfl⟩
      refine (follows_read (fact := fun _ => True) (left := []) _ (fun proof honest =>
        yields_element (rootWithin.mono mode.own_le)
          (Commitment.toBytes_digest (length_entriesRoot table)) found tableFormed.1 fun mine => by
            rw [honest mine, List.append_nil]) ?_ fun _ => ?_).weaken
        (fun _ _ h => ⟨h, trivial⟩) fun _ _ _ _ h => h
      · dsimp only
        refine Follows.weaken (before := Popped mode state [] count) ?_ (fun _ _ h => h.1)
          fun _ _ _ _ h => h
        by_cases right : element.type = type
        · change Follows _ _ _ (if element.type ≠ type then _ else _) _
          rw [ite_eq_right (not_not_intro right)]
          cases value : element.value with
          | refNull =>
            rw [ite_eq_left (.inr rfl)]
            exact .fail fun _ _ h => h.stands.view
          | funcRef function =>
            have small : (raw (.funcRef function)).content.toNat = function.toNat := raw_content _
            have near_eq := near_index small
            have five : require ((raw (.funcRef function)).type = 5) = pure () := ite_eq_left rfl
            have full : (raw (.funcRef function)).type ≠ 4 := (by decide : (5 : UInt8) ≠ 4)
            rw [ite_eq_right (not_or.mpr ⟨not_not_intro (types.mpr right), full⟩), near_eq, five]
            exact rest function
          | _ => exact .invalid
        · change Follows _ _ _ (if element.type ≠ type then _ else _) _
          rw [ite_eq_left right, ite_eq_left (.inl (mt types.mp right))]
          exact .fail fun _ _ h => h.stands.view
      · run_grows
        exact grows _
  · run_grows
    exact grows _

/-- The instruction is one of the module that runs, so its argument is among the strings of the
machine, and its type is well formed. -/
theorem Carried.call_indirect (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) {number : Index}
    {type : FunctionType} {code : Function} (inModule : code ∈ module.functions)
    (inCode : .call_indirect number type ∈ code) :
    Carried mode context supply blobProof state module (.call_indirect number type) := by
  refine ⟨.call_indirect, rfl, ?_⟩
  have asked : (Instruction.call_indirect number type).argument.digest.toBytes =
    (Instruction.call_indirect number type).argument.bytes :=
      Commitment.toBytes_digest (Commitment.length_keccak _)
  generalize (Instruction.call_indirect number type).argument.digest = argument at asked ⊢
  unfold Operation.run indirect
  dsimp only
  rw [bind_assoc]
  refine (follows_popInteger (by decide) .w32).bind (fun index index' => ?_) fun _ => by run_grows
  refine .assume (fact := index = index' ∧ state.active.values[0]? = some (.i32 index'))
    (fun _ _ h => ⟨h.1, h.2.1⟩) fun ⟨same, top⟩ => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 1) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  rw [bind_assoc]
  refine follows_module_known here (fun _ _ h => h) ?_
  refine follows_module (fun _ _ h => h) fun module' here' => ?_
  cases here.symm.trans here'
  have formed := standing.modules _ (List.mem_of_getElem? here)
  have shown : (Instruction.shown state module supply blobProof (.call_indirect number type)).bytes =
      (shownEntry module number.toNat index.toNat type).bytes := by
    unfold Instruction.shown
    dsimp only
    rw [integerAt_eq top]
  rw [shown]
  exact follows_entry (standing.running here) formed
    (fun mine => ((standing.sizes mine).2 _ (List.mem_of_getElem? here)).tableCount)
    (argument_within (standing.running here) inModule inCode)
    (formed.types _ inModule _ _ inCode)
    (moduleView_shows (standing.memory_lt here)).tables asked
    (fun function => follows_pc (fun _ _ h => h.pushed) (fun shown now pc pc' _ _ _ => by
      rw [pc, pc']
      exact follows_callForCaller here fun _ _ h => h.pushed) here) fun _ => by run_grows

end Blanc.Nitro.Check
