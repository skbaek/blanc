import Blanc.Nitro.Wavm.WellFormed
import Blanc.Nitro.Wavm.Witness

/-!
# How long the proof of an honest party can be

`Machine.witness_length_le` bounds the proof bytes of an honest party: 9,200 bytes, and the preimage
or the message that the step reads.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain

/--
The number of bytes of the preimage or of the message that is supplied.
-/
def Supply.size : Supply → Nat
  | .preimage content | .message _ _ content => content.length
  -- Of a module only its number is shown.
  | _ => 0

namespace Commitment

/-- The number of bytes that a commitment stands for. -/
def size (commitment : Commitment) : Nat := commitment.bytes.length

theorem size_append (a b : Commitment) : (a ++ b).size = a.size + b.size :=
  List.length_append

theorem size_keccak (a : Commitment) : (keccak a).size = 32 := U256.length_toBytes _

theorem size_raw (content : Bytes) : (raw content).size = content.length := rfl

end Commitment

open Commitment

theorem length_bigEndian : ∀ size value, (bigEndian size value).length = size
  | 0, _ => rfl
  | size + 1, value => by
    unfold bigEndian
    rw [List.length_append, length_bigEndian size]
    rfl

theorem size_number (size value : Nat) : (number size value).size = size := length_bigEndian _ _

theorem size_word (hash : Hash32) : (word hash).size = 32 := U256.length_toBytes _

theorem size_zeroHash : zeroHash.size = 32 := List.length_replicate

theorem size_absentHash : absentHash.size = 32 := List.length_replicate

theorem size_join {k : Nat} : ∀ {parts : List Commitment}, (∀ c ∈ parts, c.size = k) →
    (join parts).size = k * parts.length
  | [], _ => rfl
  | c :: parts, h => by
    unfold join
    rw [size_append, h c List.mem_cons_self,
      size_join fun d hd => h d (List.mem_cons_of_mem _ hd), List.length_cons]
    ring

theorem size_merkleNode {tag : String} {leaf : Nat → Commitment}
    (leaves : ∀ i, (leaf i).size = 32) :
    ∀ height index, (merkleNode tag leaf height index).size = 32
  | 0, index => leaves index
  | _ + 1, _ => size_keccak _

theorem size_merkleProof {tag : String} {leaf : Nat → Commitment}
    (leaves : ∀ i, (leaf i).size = 32) (height index : Nat) :
    (merkleProof tag leaf height index).size = 1 + 32 * height := by
  unfold merkleProof
  rw [size_append, size_number, size_join (k := 32), List.length_map, List.length_range]
  intro c hc
  obtain ⟨layer, -, rfl⟩ := List.mem_map.mp hc
  exact size_merkleNode leaves _ _

theorem size_leafAt {leaves : List Commitment} (hashes : ∀ c ∈ leaves, c.size = 32) (i : Nat) :
    (leafAt leaves i).size = 32 := by
  unfold leafAt
  rw [List.getD_eq_getElem?_getD]
  cases h : leaves[i]? with
  | none => exact size_zeroHash
  | some c => exact hashes c (List.mem_of_getElem? h)

/-- Hashes as the leaves of a tree with at most `2 ^ h` leaves. -/
theorem size_listProof {tag : String} {leaves : List Commitment} {h : Nat}
    (hashes : ∀ c ∈ leaves, c.size = 32) (room : leaves.length ≤ 2 ^ h) (index : Nat) :
    (listProof tag leaves index).size ≤ 1 + 32 * h := by
  unfold listProof
  rw [size_merkleProof (size_leafAt hashes)]
  have := Nat.clog_le_of_le_pow room
  omega

theorem size_mapRoot {α : Type _} {tag : String} {f : α → Commitment}
    (hashes : ∀ a, (f a).size = 32) (l : List α) : (merkleRoot tag (l.map f)).size = 32 := by
  refine size_merkleNode (size_leafAt fun c hc => ?_) _ _
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hc
  exact hashes a

theorem Table.size_commitment (table : Table) : table.commitment.size = 32 := size_keccak _
theorem Function.size_commitment (code : Function) : code.commitment.size = 32 := size_keccak _
theorem Module.size_commitment (module : Module) : module.commitment.size = 32 := size_keccak _
theorem TableElement.size_commitment (element : TableElement) : element.commitment.size = 32 :=
  size_keccak _
theorem FunctionType.size_commitment (type : FunctionType) : type.commitment.size = 32 :=
  size_keccak _
theorem Value.size_commitment (value : Value) : value.commitment.size = 32 := size_keccak _
theorem Memory.size_leafCommitment (memory : Memory) (position : Nat) :
    (memory.leafCommitment position).size = 32 := size_keccak _

theorem size_merkleRoot {tag : String} {leaves : List Commitment}
    (hashes : ∀ c ∈ leaves, c.size = 32) : (merkleRoot tag leaves).size = 32 :=
  size_merkleNode (size_leafAt hashes) _ _

theorem size_stackHash (tag : String) (items : List Commitment) :
    (stackHash tag items).size = 32 := by
  cases items with
  | nil => exact size_zeroHash
  | cons => exact size_keccak _

private theorem of_map {α : Type _} {f : α → Commitment} {k : Nat} (h : ∀ a, (f a).size = k)
    (l : List α) : ∀ c ∈ l.map f, c.size = k := by
  intro c hc
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hc
  exact h a

theorem Value.size_encoding (value : Value) : value.encoding.size = 33 := by
  unfold Value.encoding
  rw [size_append, size_number]
  rfl

theorem size_variablesRoot (values : List Value) : (variablesRoot values).size = 32 :=
  size_mapRoot Value.size_commitment _

theorem Instruction.size_argument (instruction : Instruction) : instruction.argument.size = 32 := by
  cases instruction <;>
    first
    | exact size_number _ _
    | exact size_keccak _
    | exact size_variablesRoot _

theorem Instruction.size_encoding (instruction : Instruction) : instruction.encoding.size = 34 := by
  unfold Instruction.encoding
  rw [size_append, size_number, size_argument]

theorem Function.size_chunk (code : Function) (position : Nat) :
    (code.chunk position).size ≤ 2177 := by
  unfold Function.chunk
  dsimp only
  rw [size_append, size_number, size_join (of_map Instruction.size_encoding _), List.length_map]
  have := List.length_take_le chunkSize (code.drop (chunkSize * position))
  unfold chunkSize at this ⊢
  omega

theorem Memory.size_leaf (memory : Memory) (position : Nat) : (memory.leaf position).size = 32 :=
  List.takeD_length _ _ _

theorem Memory.size_encoding (memory : Memory) : memory.encoding.size = 48 := by
  unfold Memory.encoding
  rw [size_append, size_append, size_number, size_number,
    size_merkleNode memory.size_leafCommitment]

theorem Table.size_encoding (table : Table) : table.encoding.size = 41 := by
  unfold Table.encoding
  rw [size_append, size_append, size_number, size_mapRoot TableElement.size_commitment]
  rfl

theorem Module.size_encoding (module : Module) (memory : Commitment) :
    (module.encoding memory).size = 132 + memory.size := by
  unfold Module.encoding
  rw [size_append, size_append, size_append, size_append, size_append, size_variablesRoot,
    size_mapRoot Table.size_commitment, size_mapRoot Function.size_commitment, size_word,
    size_number]
  omega

theorem Frame.size_encoding (frame : Frame) (returnTo : Commitment) :
    (frame.encoding returnTo).size = 40 + returnTo.size := by
  unfold Frame.encoding
  rw [size_append, size_append, size_append, size_variablesRoot, size_number, size_number]
  omega

theorem GlobalState.size_encoding (state : GlobalState) : state.encoding.size = 80 := by
  unfold GlobalState.encoding
  rw [size_append, size_append, size_append, size_word, size_word, size_number, size_number]

theorem size_shownValues (count : Nat) (values : List Value) :
    (shownValues count values).size ≤ 64 + 33 * count := by
  unfold shownValues
  dsimp only
  rw [size_append, size_append, size_number, size_join (of_map Value.size_encoding _),
    List.length_map, List.length_reverse]
  have : (valuesHash (values.drop count)).size = 32 := size_stackHash _ _
  have := List.length_take_le count values
  omega

private theorem size_headD {items : List Commitment} (hashes : ∀ c ∈ items, c.size = 32) :
    (items.headD absentHash).size = 32 := by
  cases items with
  | nil => exact size_absentHash
  | cons c => exact hashes c List.mem_cons_self

theorem Running.size_waiting {hash : Thread → Commitment} (hashes : ∀ t, (hash t).size = 32)
    (state : Running) : (state.waiting hash).size = 64 := by
  unfold Running.waiting
  rw [size_append, size_stackHash]
  split
  · rw [size_headD (of_map hashes _)]
  · rw [hashes]

theorem Running.size_shown (state : Running) : state.shown.size ≤ 603 := by
  have values := size_shownValues 3 state.active.values
  have internal := size_shownValues 1 state.internalStack
  have frames : state.active.shownFrames.size ≤ 106 := by
    unfold Thread.shownFrames
    split
    · rw [size_append, size_zeroHash, size_number]
      decide
    · rw [size_append, size_append, size_number, Frame.size_encoding, Value.size_encoding]
      have : ∀ t : Thread, t.framesHash.size = 32 := fun _ => size_stackHash _ _
      rw [this]
  have rest : state.rest.size = 108 := by
    unfold Running.rest
    have : (modulesRoot state.modules).size = 32 := size_mapRoot Module.size_commitment _
    rw [size_append, size_append, size_append, size_number, this]
    have : (recoveryWord state.recovery).size = 32 := by
      cases state.recovery with
      | none => exact size_absentHash
      | some => exact size_number _ _
    rw [this]
    have : state.globalState.commitment.size = 32 := size_keccak _
    rw [this]
  unfold Running.shown
  rw [size_append, size_append, size_append, size_append, size_append, size_append, size_number,
    Running.size_waiting (hash := Thread.valuesHash) fun _ => size_stackHash _ _,
    Running.size_waiting (hash := Thread.framesHash) fun _ => size_stackHash _ _]
  omega

theorem size_shownModule {modules : List Module} (room : modules.length ≤ 2 ^ 32) (index : Nat)
    (module : Module) : (shownModule modules index module).size ≤ 1205 := by
  unfold shownModule
  rw [size_append, Module.size_encoding, Memory.size_encoding]
  have := size_listProof (tag := "Module merkle tree:") (leaves := modules.map Module.commitment)
    (of_map (fun _ => size_keccak _) _) (by rwa [List.length_map]) index
  omega

/-! ## What the instructions show -/

private theorem size_none : (raw []).size = 0 := rfl

theorem size_shownVariable {values : List Value} (room : values.length ≤ 2 ^ 32) (index : Nat) :
    (shownVariable values index).size ≤ 1058 := by
  unfold shownVariable
  rw [size_append, size_join (of_map Value.size_encoding _), List.length_map]
  have := size_listProof (tag := "Value merkle tree:") (leaves := values.map Value.commitment)
    (of_map (fun _ => size_keccak _) _) (by rwa [List.length_map]) index
  have : values[index]?.toList.length ≤ 1 := by
    cases values[index]? with
    | none => decide
    | some _ => exact Nat.le_refl 1
  omega

theorem Memory.size_shownLeaf (memory : Memory) (position : Nat) :
    (memory.shownLeaf position).size = 897 := by
  unfold Memory.shownLeaf
  rw [size_append, Memory.size_leaf, size_merkleProof memory.size_leafCommitment]
  rfl

theorem Memory.size_shownBytes (memory after : Memory) (address size : Nat) :
    (memory.shownBytes after address size).size ≤ 1794 := by
  unfold Memory.shownBytes
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · rw [Memory.size_shownLeaf]
      decide
    · rw [size_append, size_append, Memory.size_shownLeaf, Memory.size_leaf,
        size_merkleProof after.size_leafCommitment]
      decide

theorem Memory.size_shownWord (memory : Memory) (address : Nat) :
    (memory.shownWord address).size ≤ 897 := by
  unfold Memory.shownWord
  split
  · exact (Memory.size_shownLeaf _ _).le
  · exact Nat.zero_le _

theorem size_shownLastModule {modules : List Module} (room : modules.length ≤ 2 ^ 32) :
    (shownLastModule modules).size ≤ 2234 := by
  have proof := size_listProof (tag := "Module merkle tree:")
    (leaves := modules.map Module.commitment) (of_map (fun _ => size_keccak _) _)
    (by rwa [List.length_map])
  unfold shownLastModule
  dsimp only
  split
  · exact Nat.zero_le _
  · have last := proof (modules.length - 1)
    have next := proof modules.length
    rw [size_append, size_append, size_append, Module.size_encoding, Memory.size_encoding,
      size_number]
    split
    · rw [size_none]
      omega
    · omega

theorem size_shownEntry {module : Module} (wellFormed : module.WellFormed)
    (indices : module.IndicesFit)
    (tableNumber index : Nat) (type : FunctionType) :
    (shownEntry module tableNumber index type).size ≤ 2196 := by
  unfold shownEntry
  split
  · exact Nat.zero_le _
  · rename_i table found
    have := size_listProof (tag := "Table merkle tree:")
      (leaves := module.tables.map Table.commitment) (of_map (fun _ => size_keccak _) _)
      (h := 32) (by rw [List.length_map]; exact indices.tableCount.le) tableNumber
    have := size_listProof (tag := "Table element merkle tree:")
      (leaves := table.elements.map TableElement.commitment) (of_map (fun _ => size_keccak _) _)
      (h := 32)
      (by rw [List.length_map]; exact (wellFormed.tables _ (List.mem_of_getElem? found)).1.le)
      index
    rw [size_append, size_append, size_append, size_append, size_number,
      FunctionType.size_commitment, Table.size_encoding]
    split
    · rw [size_none]
      omega
    · rw [size_append, size_append, FunctionType.size_commitment, Value.size_encoding]
      omega

theorem size_shownBelow (cothreads : List Thread) {hash : Thread → Commitment}
    (hashes : ∀ t, (hash t).size = 32) : (shownBelow cothreads hash).size = 64 := by
  unfold shownBelow
  rw [size_append, size_stackHash, size_headD (of_map hashes _)]

theorem size_shownInstruction {module : Module} (indices : module.IndicesFit)
    (pc : ProgramCounter) : (shownInstruction pc module).size ≤ 4227 := by
  unfold shownInstruction
  dsimp only
  have short : ((module.functions[pc.function.toNat]?).getD []).length < 2 ^ 32 := by
    cases h : module.functions[pc.function.toNat]? with
    | none => decide
    | some code => exact indices.instructionCount _ (List.mem_of_getElem? h)
  generalize (module.functions[pc.function.toNat]?).getD [] = code at *
  have := Function.size_chunk code (pc.instruction.toNat / chunkSize)
  have := size_listProof (tag := "Instruction merkle tree:") (leaves := code.chunks)
    (of_map (fun _ => size_keccak _) _) (h := 32) (by
      unfold Function.chunks chunkSize
      rw [List.length_map, List.length_range]
      omega) (pc.instruction.toNat / chunkSize)
  have := size_listProof (tag := "Function merkle tree:")
    (leaves := module.functions.map Function.commitment) (of_map (fun _ => size_keccak _) _)
    (h := 32) (by rw [List.length_map]; exact indices.functionCount.le) pc.function.toNat
  rw [size_append, size_append]
  omega

theorem Instruction.size_shown {state : Running} {module : Module} {supply : Supply}
    {blobProof : Bytes} (indices : (Machine.running state).IndicesFit)
    (wellFormed : module.WellFormed) (moduleIndices : module.IndicesFit)
    (blob : blobProof.length ≤ 192)
    (instruction : Instruction) :
    (instruction.shown state module supply blobProof).size ≤ 3131 + supply.size := by
  have word := module.memory.size_shownWord
  have globals := size_shownVariable moduleIndices.globalCount.le
  have locals : (state.active.frames.head?.elim [] Frame.locals).length ≤ 2 ^ 32 := by
    cases h : state.active.frames with
    | nil => decide
    | cons f _ =>
      refine (indices.2 state.active ?_ f (h ▸ List.mem_cons_self)).le
      unfold Running.active
      split
      · exact List.mem_cons_self
      · cases state.cothreads with
        | nil => exact List.mem_cons_self
        | cons t _ => exact List.mem_cons_of_mem _ List.mem_cons_self
  have last := size_shownLastModule indices.1.1
  cases instruction
  case local_get => exact (size_shownVariable locals _).trans (by omega)
  case local_set => exact (size_shownVariable locals _).trans (by omega)
  case global_get => exact (globals _).trans (by omega)
  case global_set => exact (globals _).trans (by omega)
  case load => exact (Memory.size_shownBytes _ _ _ _).trans (by omega)
  case store => exact (Memory.size_shownBytes _ _ _ _).trans (by omega)
  case call_indirect => exact (size_shownEntry wellFormed moduleIndices _ _ _).trans (by omega)
  case get_global_state_u64 => exact (GlobalState.size_encoding _).le.trans (by omega)
  case set_global_state_u64 => exact (GlobalState.size_encoding _).le.trans (by omega)
  case unlink_module => exact last.trans (by omega)
  case cross_module_internal_call =>
    unfold Instruction.shown
    dsimp only
    split
    · exact Nat.zero_le _
    · exact (size_shownModule indices.1.1 _ _).trans (by omega)
  case get_global_state_bytes32 =>
    unfold Instruction.shown
    dsimp only
    have := word (integerAt state.active.values 0)
    rw [size_append, GlobalState.size_encoding]
    omega
  case set_global_state_bytes32 =>
    unfold Instruction.shown
    dsimp only
    have := word (integerAt state.active.values 0)
    rw [size_append, GlobalState.size_encoding]
    omega
  case read_preimage =>
    unfold Instruction.shown
    dsimp only
    have := word (integerAt state.active.values 1)
    rw [size_append, size_append, size_number]
    split
    · rw [size_raw]
      omega
    · rw [size_raw]
      unfold Supply.size
      dsimp only
      omega
    · rw [size_none]
      omega
  case read_inbox_message =>
    unfold Instruction.shown
    dsimp only
    have := word (integerAt state.active.values 1)
    rw [size_append, size_append, size_number]
    split
    · rw [size_raw]
      unfold Supply.size
      dsimp only
      omega
    · rw [size_none]
      omega
  case link_module =>
    unfold Instruction.shown
    dsimp only
    have := word (integerAt state.active.values 0)
    rw [size_append]
    omega
  case pop_cothread =>
    unfold Instruction.shown
    dsimp only
    rw [size_append, size_shownBelow _ (hash := Thread.valuesHash) fun _ => size_stackHash _ _,
      size_shownBelow _ (hash := Thread.framesHash) fun _ => size_stackHash _ _]
    omega
  all_goals exact Nat.zero_le _

/--
The proof of an honest party has at most 9,200 bytes besides the preimage or the message that the
step reads. A blob is not sent, only 192 bytes about it.
-/
theorem Machine.witness_length_le {step : Nat} {supply : Supply} {blobProof : Bytes}
    {machine : Machine} (wellFormed : machine.WellFormed) (indices : machine.IndicesFit)
    (blob : blobProof.length ≤ 192) :
    (machine.witness step supply blobProof).bytes.length ≤ 9200 + supply.size := by
  change (machine.witness step supply blobProof).size ≤ _
  have stopped : ∀ status globalState, (shownStopped status globalState).size = 478 := by
    intro status globalState
    unfold shownStopped
    rw [size_append, size_append, size_append, size_append, size_number, size_raw, size_raw,
      List.length_replicate, List.length_replicate, GlobalState.size_encoding]
    have : globalState.commitment.size = 32 := size_keccak _
    rw [this]
  cases machine with
  | finished globalState => exact (stopped 1 globalState).le.trans (by omega)
  | errored globalState => exact (stopped 2 globalState).le.trans (by omega)
  | running state =>
    have shown := state.size_shown
    unfold Machine.witness
    dsimp only
    split
    · rename_i module instruction found _
      have good := wellFormed _ (List.mem_of_getElem? found)
      have small := indices.1.2 _ (List.mem_of_getElem? found)
      have := size_shownModule indices.1.1 state.pc.module.toNat module
      have := size_shownInstruction small state.pc
      have := instruction.size_shown (supply := supply) indices good small blob
      rw [size_append]
      split
      · rw [size_none]
        omega
      · rw [size_append, size_append]
        omega
    · exact shown.trans (by omega)

end Blanc.Nitro
