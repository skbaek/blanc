import Blanc.Nitro.Check.Parse

/-!
# Reading the instruction
-/

namespace Blanc.Nitro.Check

open Jaune

/-- An instruction as a program reads it. -/
def rawInstruction (instruction : Instruction) : RawInstruction :=
  ⟨instruction.opcode, instruction.argument.digest⟩

theorem opcode_lt (instruction : Instruction) : instruction.opcode < 2 ^ 16 := by
  cases instruction with
  | load operation _ => cases operation <;> exact Nat.le_of_ble_eq_true rfl
  | store operation _ => cases operation <;> exact Nat.le_of_ble_eq_true rfl
  | eqz width => cases width <;> exact Nat.le_of_ble_eq_true rfl
  | compare width operation => cases width <;> cases operation <;> exact Nat.le_of_ble_eq_true rfl
  | count width operation => cases width <;> cases operation <;> exact Nat.le_of_ble_eq_true rfl
  | compute width operation => cases width <;> cases operation <;> exact Nat.le_of_ble_eq_true rfl
  | convert operation => cases operation <;> exact Nat.le_of_ble_eq_true rfl
  | _ => exact Nat.le_of_ble_eq_true rfl

theorem length_argument (instruction : Instruction) : instruction.argument.bytes.length = 32 := by
  cases instruction <;> first
    | exact length_number _ _
    | exact Commitment.length_keccak _
    | exact length_variablesRoot _

theorem length_encoding (instruction : Instruction) : instruction.encoding.bytes.length = 34 := by
  rw [Instruction.encoding, Commitment.length_append, length_number, length_argument]

theorem length_rawEncoding (instruction : RawInstruction) :
    instruction.encoding.bytes.length = 34 := by
  rw [RawInstruction.encoding, Commitment.length_append, length_number, length_word]

theorem length_join {size : Nat} : ∀ {parts : List Commitment},
    (∀ part ∈ parts, part.bytes.length = size) → (join parts).bytes.length = size * parts.length
  | [], _ => rfl
  | part :: parts, each => by
    rw [join, Commitment.length_append, each part List.mem_cons_self,
      length_join fun part h => each part (List.mem_cons_of_mem _ h), List.length_cons, Nat.mul_succ,
      Nat.add_comm]

/-! ## What is read is in range -/

theorem number_lt {size value : Nat} {proof proof' : Proof}
    (ran : Reading.number size proof = some (value, proof')) : value < 256 ^ size := by
  obtain ⟨⟨bytes, proof1⟩, took, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  unfold Reading.take at took
  split at took
  · rename_i enough
    cases took
    refine (Bytes.toNat_lt _).trans_eq ?_
    rw [List.length_take_of_le enough]
  · cases took

theorem many_all {α : Type} {item : Reading α} {good : α → Prop}
    (each : ∀ proof value proof', item proof = some (value, proof') → good value) :
    ∀ {count : Nat} {values : List α} {proof proof' : Proof},
      Reading.many item count proof = some (values, proof') →
      values.length = count ∧ ∀ value ∈ values, good value
  | 0, _, _, _, ran => by
    cases ran
    exact ⟨rfl, fun _ h => nomatch h⟩
  | count + 1, _, _, _, ran => by
    obtain ⟨⟨first, proof1⟩, one, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨others, proof2⟩, two, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    obtain ⟨length, all⟩ := many_all each two
    refine ⟨congrArg (· + 1) length, fun value h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact each _ _ _ one
    · exact all value h

theorem instructions_all {chunk : List RawInstruction} {proof proof' : Proof}
    (ran : Reading.instructions proof = some (chunk, proof')) :
    chunk.length < 256 ∧ ∀ instruction ∈ chunk, instruction.opcode < 2 ^ 16 := by
  obtain ⟨⟨count, proof1⟩, one, ran⟩ := Option.bind_eq_some_iff.mp ran
  have := many_all (good := fun instruction : RawInstruction => instruction.opcode < 2 ^ 16)
    (fun proof value proof' ran => by
      obtain ⟨⟨opcode, proof1⟩, one, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨argument, proof2⟩, two, ran⟩ := Option.bind_eq_some_iff.mp ran
      cases ran
      exact number_lt one) ran
  exact ⟨this.1.trans_lt (number_lt one), this.2⟩

/-- Instructions with the same bytes are the same. -/
theorem instructions_eq : ∀ {chunk : List RawInstruction} {code : List Instruction},
    (∀ instruction ∈ chunk, instruction.opcode < 2 ^ 16) → chunk.length = code.length →
      (join (chunk.map RawInstruction.encoding)).bytes = (join (code.map Instruction.encoding)).bytes →
      chunk = code.map rawInstruction
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, length, _ => nomatch length
  | _ :: _, [], _, length, _ => nomatch length
  | first :: chunk, instruction :: code, small, length, same => by
    obtain ⟨one, two⟩ := append_split same
      ((length_rawEncoding first).trans (length_encoding instruction).symm)
    obtain ⟨opcode, argument⟩ := append_split one
      ((length_number _ _).trans (length_number _ _).symm)
    rw [instructions_eq (fun i h => small i (List.mem_cons_of_mem _ h)) (Nat.succ.inj length) two,
      List.map_cons]
    obtain ⟨number, word⟩ := first
    congr 1
    unfold rawInstruction
    congr 1
    · exact bigEndian_inj (size := 2) (small _ List.mem_cons_self) (opcode_lt instruction) opcode
    · exact toBytes_inj (argument.trans (Commitment.toBytes_digest (length_argument _)).symm)

/-! ## The honest instructions -/

theorem reads_instructions {code : List Instruction} (few : code.length < 256) :
    Reads Reading.instructions
      (number 1 code.length ++ join (code.map Instruction.encoding)).bytes
      (code.map rawInstruction) :=
  (Reads.number (size := 1) few).bind (text' := _) (Reads.many (text := Instruction.encoding)
    (read := rawInstruction) fun instruction _ =>
      (Reads.number (size := 2) (opcode_lt instruction)).bind (text' := _)
        ((Reads.hash (length_argument instruction)).map
          (f := fun argument => (⟨instruction.opcode, argument⟩ : RawInstruction))))

/-! ## The instruction in any proof -/

/-- The instructions in a leaf of the tree of a function. -/
def chunkOf (code : Function) (position : Nat) : List Instruction :=
  (code.drop (chunkSize * position)).take chunkSize

theorem chunkOf_length (code : Function) (position : Nat) : (chunkOf code position).length ≤ 64 :=
  List.length_take_le _ _

theorem chunkOf_get (code : Function) (index : Nat) :
    (chunkOf code (index / chunkSize))[index % chunkSize]? = code[index]? := by
  unfold chunkOf
  rw [List.getElem?_take_of_lt (Nat.mod_lt _ (by decide)), List.getElem?_drop, Nat.div_add_mod]

theorem length_chunk (code : Function) (position : Nat) :
    ("Instructions:" ++ code.chunk position : Commitment).bytes.length =
      14 + 34 * (chunkOf code position).length := by
  have tag : (Commitment.raw (Chain.asciiBytes "Instructions:")).bytes.length = 13 := by
    decide +kernel
  have : (join ((chunkOf code position).map Instruction.encoding)).bytes.length =
      34 * (chunkOf code position).length := by
    rw [length_join (length_map_commitment length_encoding), List.length_map]
  have eq : code.chunk position = number 1 (chunkOf code position).length ++
    join ((chunkOf code position).map Instruction.encoding) := rfl
  rw [eq, Commitment.length_append, Commitment.length_append, tag, length_number, this]
  omega

theorem chunks_get {code : Function} {index : Nat} (small : index < code.length) :
    code.chunks[index / chunkSize]? = some (code.chunkCommitment (index / chunkSize)) := by
  unfold Function.chunks
  rw [List.getElem?_map, List.getElem?_range (by unfold chunkSize; omega)]
  rfl

theorem length_instructionTag : (Chain.asciiBytes "Instruction merkle tree:").length = 24 := by
  decide +kernel

theorem length_functionTag : (Chain.asciiBytes "Function merkle tree:").length = 21 := by
  decide +kernel

theorem length_function {root : Commitment} (length : root.bytes.length = 32) :
    ("Function:" ++ root : Commitment).bytes.length ≠
      (Chain.asciiBytes "Function merkle tree:").length + 64 := by
  have tag : (Commitment.raw (Chain.asciiBytes "Function:")).bytes.length = 9 := by decide +kernel
  rw [Commitment.length_append, tag, length, length_functionTag]
  decide

theorem length_codeRoot (code : Function) :
    (merkleRoot "Instruction merkle tree:" code.chunks).bytes.length = 32 :=
  length_merkleRoot (length_map_commitment fun _ => Commitment.length_keccak _)

/-- The instruction that is read is the one that the module comes to next. -/
theorem gives_instruction {mode : Mode} {module : Module} {pc : ProgramCounter} {root : Hash32}
    {code : Function} {instruction : Instruction}
    (within : (merkleRoot "Function merkle tree:"
      (module.functions.map Function.commitment)).Within mode.strings)
    (same : root.toBytes = (merkleRoot "Function merkle tree:"
      (module.functions.map Function.commitment)).bytes)
    (here : module.functions[pc.function.toNat]? = some code)
    (next : code[pc.instruction.toNat]? = some instruction)
    (sizes : mode.honest → module.functions.length < 2 ^ 32 ∧ code.length < 2 ^ 32)
    {proof : Proof} {left : Bytes}
    (honest : mode.honest → proof.rest = (shownInstruction pc module).bytes ++ left) :
    Gives mode (fun r proof' => r = rawInstruction instruction ∧ (mode.honest → proof'.rest = left))
      (Reading.instruction pc root proof) := by
  have inside := (List.getElem?_eq_some_iff.mp next).1
  have chunkHere := chunks_get inside
  have got : ((chunkOf code (pc.instruction.toNat / chunkSize)).map rawInstruction)[
      pc.instruction.toNat % chunkSize]? = some (rawInstruction instruction) := by
    rw [List.getElem?_map, chunkOf_get, next]
    rfl
  have functionLengths : ∀ item ∈ module.functions.map Function.commitment, item.bytes.length = 32 :=
    length_map_commitment fun _ => Commitment.length_keccak _
  have chunkLengths : ∀ item ∈ code.chunks, item.bytes.length = 32 :=
    length_map_commitment fun _ => Commitment.length_keccak _
  by_cases mine : mode.honest
  · have chunkSame : (chunkCommitment ((chunkOf code (pc.instruction.toNat / chunkSize)).map
        rawInstruction)).bytes = (leafAt code.chunks (pc.instruction.toNat / chunkSize)).bytes := by
      have eq : leafAt code.chunks (pc.instruction.toNat / chunkSize) =
          code.chunkCommitment (pc.instruction.toNat / chunkSize) := by
        rw [leafAt, List.getD_eq_getElem?_getD, chunkHere]
        rfl
      rw [eq]
      refine keccak_congr (append_congr rfl (append_congr ?_ ?_))
      · rw [List.length_map]
        rfl
      · show _ = (join ((chunkOf code _).map Instruction.encoding)).bytes
        induction chunkOf code (pc.instruction.toNat / chunkSize) with
        | nil => rfl
        | cons first others ih =>
          exact append_congr (append_congr rfl
            (Commitment.toBytes_digest (length_argument first))) ih
    have chunkSmall := lt_pow_clog (List.getElem?_eq_some_iff.mp chunkHere).1
    obtain ⟨codeRoot, codeFolded, codeSame⟩ := fold_update (tag := "Instruction merkle tree:")
      (other := leafAt code.chunks) chunkSmall (length_leafAt chunkLengths) (fun _ _ => rfl) chunkSame
    have functionSame : (Commitment.keccak ("Function:" ++ codeRoot)).bytes =
        (leafAt (module.functions.map Function.commitment) pc.function.toNat).bytes := by
      have eq : leafAt (module.functions.map Function.commitment) pc.function.toNat =
          code.commitment := by
        rw [leafAt, List.getD_eq_getElem?_getD, List.getElem?_map, here]
        rfl
      rw [eq]
      exact keccak_congr (append_congr rfl codeSame)
    have functionSmall : pc.function.toNat <
        2 ^ Nat.clog 2 (module.functions.map Function.commitment).length :=
      lt_pow_clog (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp here).1)
    obtain ⟨top, functionFolded, topSame⟩ := fold_update (tag := "Function merkle tree:")
      (other := leafAt (module.functions.map Function.commitment)) functionSmall
      (length_leafAt functionLengths) (fun _ _ => rfl) functionSame
    have low : Nat.clog 2 code.chunks.length < 256 := by
      have : code.chunks.length ≤ 2 ^ 32 := by
        have := (sizes mine).2
        unfold Function.chunks chunkSize
        rw [List.length_map, List.length_range]
        omega
      have := Nat.clog_le_of_le_pow (b := 2) this
      omega
    have low' : Nat.clog 2 (module.functions.map Function.commitment).length < 256 := by
      rw [List.length_map]
      have := Nat.clog_le_of_le_pow (b := 2) (sizes mine).1.le
      omega
    have reads : Reads (Reading.instruction pc root) (shownInstruction pc module).bytes
        (rawInstruction instruction) := by
      refine Reads.cast (part := Reading.instruction pc root)
        ((reads_instructions (code := chunkOf code (pc.instruction.toNat / chunkSize))
          (Nat.lt_of_le_of_lt (chunkOf_length _ _) (by decide))).bind
        ((reads_path (tag := "Instruction merkle tree:")
          (index := pc.instruction.toNat / chunkSize) (length_leafAt chunkLengths) low).bind
        ((reads_path (tag := "Function merkle tree:") (index := pc.function.toNat)
          (length_leafAt functionLengths) low').bind
        ((Reads.orRefuse codeFolded).bind ((Reads.orRefuse functionFolded).bind ((Reads.folded _).bind
        ((Reads.compare (topSame.trans same.symm)).bind (Reads.orRefuse got)))))))) ?_
      unfold shownInstruction
      rw [here]
      simp only [Commitment.bytes_append, List.append_assoc, List.append_nil]
      rfl
    obtain ⟨proof', ran, rest⟩ := reads proof left (honest mine)
    rw [ran]
    exact fun _ => ⟨rfl, fun _ => rest⟩
  · cases ran : Reading.instruction pc root proof with
    | none => exact mine
    | some r =>
      obtain ⟨read, proof'⟩ := r
      intro fair
      refine ⟨?_, fun h => absurd h mine⟩
      obtain ⟨⟨chunk, proof1⟩, chunkRead, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨codePath, proof2⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨functionPath, proof3⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨codeRoot, proof4⟩, codeFolded, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨top, proof5⟩, functionFolded, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨_, proof6⟩, compared, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨codeFolded, -⟩ := orRefuse_eq codeFolded
      obtain ⟨functionFolded, -⟩ := orRefuse_eq functionFolded
      obtain ⟨equal, among⟩ := compare_eq compared
      obtain ⟨found, rfl⟩ := orRefuse_eq ran
      have apart := mode.apart mine
      have codeLength : codeRoot.bytes.length = 32 := by
        have : ∀ {path : List Hash32} {index : Nat} {shown root : Commitment},
            fold "Instruction merkle tree:" index shown path = some root →
              shown.bytes.length = 32 → root.bytes.length = 32 := by
          intro path
          induction path with
          | nil =>
            intro index shown root folded length
            unfold fold at folded
            split at folded <;> cases folded
            exact length
          | cons _ _ ih =>
            intro index shown root folded _
            unfold fold at folded
            exact ih folded (by split <;> exact Commitment.length_keccak _)
        exact this codeFolded (Commitment.length_keccak _)
      obtain ⟨item, itemHere, bytes, held, held', -⟩ := opened_item apart (mode.clear mine) (fun item h => by
          obtain ⟨code, -, rfl⟩ := List.mem_map.mp h
          exact ⟨_, rfl, length_function (length_codeRoot code)⟩)
        within functionFolded (fair.within mine among) (equal.trans same) (length_function codeLength)
        (by decide) (.tagged (tag := "Function:") (by decide))
      rw [List.getElem?_map, here] at itemHere
      cases itemHere
      have codeSame := (append_split (apart.open held held' bytes) rfl).2
      have chunkLength : ∀ chunk : List RawInstruction,
          ("Instructions:" ++ (number 1 chunk.length ++
            join (chunk.map RawInstruction.encoding)) : Commitment).bytes.length =
              14 + 34 * chunk.length := by
        intro chunk
        have tag : (Commitment.raw (Chain.asciiBytes "Instructions:")).bytes.length = 13 := by
          decide +kernel
        rw [Commitment.length_append, Commitment.length_append, tag, length_number,
          length_join (length_map_commitment length_rawEncoding), List.length_map]
        omega
      obtain ⟨item, itemHere, bytes, held, held', -⟩ := opened_item apart (mode.clear mine) (fun item h => by
          obtain ⟨position, -, rfl⟩ := List.mem_map.mp h
          refine ⟨_, rfl, ?_⟩
          rw [length_chunk, length_instructionTag]
          omega)
        held'.content.right codeFolded held.content.right codeSame
        (by rw [chunkLength, length_instructionTag]; omega)
        (by decide) (.tagged (tag := "Instructions:") (by decide))
      rw [chunkHere] at itemHere
      cases itemHere
      have whole := apart.open held held' bytes
      have bounds := instructions_all chunkRead
      have lengths : chunk.length = (chunkOf code (pc.instruction.toNat / chunkSize)).length := by
        have := congrArg List.length whole
        rw [chunkLength, length_chunk] at this
        omega
      have parts := (append_split (append_split whole rfl).2
        ((length_number _ _).trans (length_number _ _).symm)).2
      rw [instructions_eq bounds.2 lengths parts, got] at found
      exact (Option.some.inj found).symm

end Blanc.Nitro.Check
