import Blanc.Nitro.Check.Instructions

/-!
# Reading the machine, the module and the instruction

Each theorem is about one read: any proof that is accepted shows what is there, and the bytes of an
honest party are accepted.
-/

namespace Blanc.Nitro.Check

open Jaune

/-- A read gives something `good`, or it gives nothing and the proof is not honest. -/
def Gives {α : Type} (mode : Mode) (good : α → Proof → Prop) : Option (α × Proof) → Prop
  | none => ¬ mode.honest
  | some (a, proof) => mode.Fair proof → good a proof

/-- One read after another. -/
theorem Gives.bind {α β : Type} {mode : Mode} {part : Reading α} {next : α → Reading β}
    {good : α → Proof → Prop} {good' : β → Proof → Prop} {proof : Proof}
    (first : Gives mode good (part proof))
    (rest : ∀ a proof', good a proof' → Gives mode good' (next a proof'))
    (grows : ∀ a, Reading.Grows (next a)) : Gives mode good' ((part >>= next) proof) := by
  change Gives mode good' (Option.bind (part proof) fun r => next r.1 r.2)
  cases h : part proof with
  | none =>
    rw [h] at first
    exact first
  | some r =>
    obtain ⟨a, proof'⟩ := r
    rw [h] at first
    change Gives mode good' (next a proof')
    cases h' : next a proof' with
    | none =>
      intro honest
      have := rest a proof' (first fun no => absurd honest no)
      rw [h'] at this
      exact this honest
    | some r =>
      obtain ⟨b, proof''⟩ := r
      intro fair
      have := rest a proof' (first (fair.before (grows _ _ _ _ h')))
      rw [h'] at this
      exact this fair

/-! ## The honest machine -/

/-- What an honest proof shows of a stack. -/
def honestWindow (count : Nat) (values : List Value) : Window :=
  ⟨(values.take count).map raw, (valuesHash (values.drop count)).digest⟩

/-- What an honest proof shows of a frame. -/
def honestFrame (frame : Frame) : RawFrame :=
  ⟨raw frame.returnTo, (variablesRoot frame.locals).digest, frame.callerModule,
    frame.callerModuleInternals⟩

/-- What an honest proof shows of the frames. -/
def honestFrames : List Frame → Frames
  | [] => ⟨none, zeroHash.digest⟩
  | innermost :: outer => ⟨some (honestFrame innermost), (framesHash outer).digest⟩

/-- What an honest proof shows of the threads that do not run. -/
def honestOthers (state : Running) (hash : Thread → Commitment) : Others :=
  ⟨(idle state hash).digest, (stackHash "cothread:" (state.cothreads.tail.map hash)).digest⟩

/-- What an honest proof shows of the machine. -/
def honestView (state : Running) : View where
  values := honestWindow 3 state.active.values
  otherValues := honestOthers state Thread.valuesHash
  internal := honestWindow 1 state.internalStack
  frames := honestFrames state.active.frames
  otherFrames := honestOthers state Thread.framesHash
  globalState := state.globalState.commitment.digest
  pc := state.pc
  recovery := recoveryHash state.recovery
  modules := (modulesRoot state.modules).digest

theorem length_variablesRoot (values : List Value) : (variablesRoot values).bytes.length = 32 :=
  length_merkleRoot (length_map_commitment fun _ => Commitment.length_keccak _)

theorem length_modulesRoot (modules : List Module) : (modulesRoot modules).bytes.length = 32 :=
  length_merkleRoot (length_map_commitment fun _ => Commitment.length_keccak _)

theorem length_stackHash (tag : String) (items : List Commitment) :
    (stackHash tag items).bytes.length = 32 := by
  cases items with
  | nil => rfl
  | cons _ _ => exact Commitment.length_keccak _

theorem length_idle {state : Running} {hash : Thread → Commitment}
    (length : ∀ thread, (hash thread).bytes.length = 32) : (idle state hash).bytes.length = 32 := by
  unfold idle
  split
  · cases state.cothreads with
    | nil => rfl
    | cons first _ => exact length first
  · exact length _

theorem honestWindow_shows (count : Nat) (values : List Value) :
    (honestWindow count values).Shows values :=
  ⟨values.take count, values.drop count, (List.take_append_drop _ _).symm, rfl,
    Commitment.toBytes_digest (length_valuesHash _)⟩

theorem honestFrames_shows : ∀ frames : List Frame, (honestFrames frames).Shows frames
  | [] => Commitment.toBytes_digest rfl
  | _ :: outer => ⟨_, outer, rfl,
      ⟨rfl, Commitment.toBytes_digest (length_variablesRoot _), rfl, rfl⟩,
      Commitment.toBytes_digest (length_framesHash _)⟩

theorem honestOthers_shows (state : Running) {hash : Thread → Commitment}
    (length : ∀ thread, (hash thread).bytes.length = 32) :
    (honestOthers state hash).Shows state hash :=
  ⟨Commitment.toBytes_digest (length_idle length), Commitment.toBytes_digest (length_stackHash _ _)⟩

theorem honestView_shows {state : Running} (thread : state.recovery.isSome → state.cothreads ≠ [])
    (main : state.recovery.isSome → state.main.valuesHash.bytes ≠ absent.toBytes ∧
      state.main.framesHash.bytes ≠ absent.toBytes) : (honestView state).Shows state where
  thread
  main
  values := honestWindow_shows _ _
  otherValues := honestOthers_shows state fun _ => length_valuesHash _
  internal := honestWindow_shows _ _
  frames := honestFrames_shows _
  otherFrames := honestOthers_shows state fun _ => length_framesHash _
  globalState := Commitment.toBytes_digest (Commitment.length_keccak _)
  pc := rfl
  recovery := rfl
  modules := Commitment.toBytes_digest (length_modulesRoot _)

namespace Reads

variable {α β : Type}

/-- Read what is written, up to the grouping of the parts. -/
theorem cast {part : Reading α} {text text' : Bytes} {a : α} (h : Reads part text a)
    (same : text = text') : Reads part text' a := same ▸ h

theorem hash {commitment : Commitment} (length : commitment.bytes.length = 32) :
    Reads Reading.word commitment.bytes commitment.digest := by
  have := word commitment.digest
  rwa [Commitment.toBytes_digest length] at this

theorem many {γ : Type} {item : Reading α} {text : γ → Commitment} {read : γ → α} {parts : List γ}
    (each : ∀ part ∈ parts, Reads item (text part).bytes (read part)) :
    Reads (Reading.many item parts.length) (join (parts.map text)).bytes (parts.map read) := by
  induction parts with
  | nil => exact pure _
  | cons part parts rest =>
    exact (each part List.mem_cons_self).bind (text' := _)
      ((rest fun part h => each part (List.mem_cons_of_mem _ h)).map)

theorem window {count : Nat} (few : count < 2 ^ 256) (values : List Value) :
    Reads Reading.window (shownValues count values).bytes (honestWindow count values) := by
  have small : (values.take count).length < 256 ^ 32 :=
    Nat.lt_of_le_of_lt (List.length_take_le _ _) few
  have shown := many (item := Reading.value) (text := Value.encoding) (read := raw)
    (parts := (values.take count).reverse) fun part _ => value part
  rw [List.length_reverse] at shown
  have eq : honestWindow count values =
      ⟨((values.take count).reverse.map raw).reverse, (valuesHash (values.drop count)).digest⟩ := by
    rw [List.map_reverse, List.reverse_reverse]
    rfl
  rw [eq]
  exact ((hash (length_valuesHash (values.drop count))).bind ((number small).bind ((counted _).bind (shown.map
    (f := fun shown => (⟨shown.reverse, (valuesHash (values.drop count)).digest⟩ : Window)))))).cast
      (List.append_assoc _ _ _).symm

theorem others (state : Running) {hash : Thread → Commitment}
    (length : ∀ thread, (hash thread).bytes.length = 32) :
    Reads Reading.others (state.waiting hash).bytes (honestOthers state hash) := by
  have eq : state.waiting hash =
      idle state hash ++ stackHash "cothread:" (state.cothreads.tail.map hash) := by
    unfold Running.waiting idle
    cases state.recovery <;> rfl
  rw [eq]
  exact (Reads.hash (length_idle length)).bind (text' := _) ((Reads.hash (length_stackHash _ _)).map)

theorem frame (frame : Frame) :
    Reads Reading.frame (frame.encoding frame.returnTo.encoding).bytes (honestFrame frame) :=
  ((value _).bind ((hash (length_variablesRoot _)).bind ((index _).bind ((index _).map
    (f := fun internals => (⟨raw frame.returnTo, (variablesRoot frame.locals).digest,
      frame.callerModule, internals⟩ : RawFrame)))))).cast (by
    unfold Frame.encoding
    rw [Commitment.bytes_append, Commitment.bytes_append, Commitment.bytes_append, List.append_assoc,
      List.append_assoc])

theorem frames (thread : Thread) :
    Reads Reading.frames thread.shownFrames.bytes (honestFrames thread.frames) := by
  unfold Thread.shownFrames
  split
  · rename_i empty
    rw [empty]
    exact ((hash (commitment := zeroHash) rfl).bind ((number (size := 1) (value := 0)
      (by decide)).bind (pure (⟨none, zeroHash.digest⟩ : Frames)))).cast
        (congrArg (_ ++ ·) (List.append_nil _))
  · rename_i innermost outer eq
    rw [eq]
    exact ((hash (length_framesHash outer)).bind ((number (size := 1) (value := 1) (by decide)).bind
      ((frame innermost).map
        (f := fun top => (⟨some top, (framesHash outer).digest⟩ : Frames))))).cast
        (List.append_assoc _ _ _).symm

/-- A place in the program is written as its three numbers. -/
theorem pc_bytes (pc : ProgramCounter) : (Nitro.number 4 pc.module.toNat).bytes ++
    ((Nitro.number 4 pc.function.toNat).bytes ++ (Nitro.number 4 pc.instruction.toNat).bytes) =
      (Nitro.number 12 pc.number).bytes := by
  have := pc.module.isLt
  have := pc.function.isLt
  have := pc.instruction.isLt
  refine Chain.eq_of_toNat_eq ?_ ?_
  · rw [List.length_append, List.length_append]
    simp only [length_number]
  · rw [Chain.toNat_append, Chain.toNat_append, List.length_append]
    simp only [bytes_number, length_bigEndian, toNat_bigEndian]
    unfold ProgramCounter.number
    omega

/-- The machine after its status. -/
theorem view {state : Running} :
    Reads Reading.view (shownValues 3 state.active.values ++ state.waiting Thread.valuesHash ++
      shownValues 1 state.internalStack ++ state.active.shownFrames ++
      state.waiting Thread.framesHash ++ state.rest).bytes (honestView state) := by
  have recovery := word (recoveryHash state.recovery)
  rw [recoveryHash_toBytes] at recovery
  refine Reads.cast (part := Reading.view) ((window (count := 3) (by decide) state.active.values).bind
    ((others state (hash := Thread.valuesHash) fun _ => length_valuesHash _).bind
    ((window (count := 1) (by decide) state.internalStack).bind ((frames state.active).bind
    ((others state (hash := Thread.framesHash) fun _ => length_framesHash _).bind
    ((hash (commitment := state.globalState.commitment) (Commitment.length_keccak _)).bind
    ((index state.pc.module).bind ((index state.pc.function).bind ((index state.pc.instruction).bind
    (recovery.bind ((hash (length_modulesRoot state.modules)).map
      (f := fun modules => (
        { values := honestWindow 3 state.active.values
          otherValues := honestOthers state Thread.valuesHash
          internal := honestWindow 1 state.internalStack
          frames := honestFrames state.active.frames
          otherFrames := honestOthers state Thread.framesHash
          globalState := state.globalState.commitment.digest
          pc := state.pc
          recovery := recoveryHash state.recovery
          modules } : View))))))))))))) ?_
  unfold Running.rest
  simp only [Commitment.bytes_append, List.append_assoc, ← pc_bytes]

/-- The module, with its memory shown. -/
theorem module {module : Module} (size : module.memory.content.length < 2 ^ 64) :
    ∃ view : ModuleView, view.Shows module ∧
      Reads Reading.module (module.encoding module.memory.encoding).bytes view := by
  have tables : (merkleRoot "Table merkle tree:" (module.tables.map Table.commitment)).bytes.length =
    32 := length_merkleRoot (length_map_commitment fun _ => Commitment.length_keccak _)
  have functions : (merkleRoot "Function merkle tree:"
      (module.functions.map Function.commitment)).bytes.length = 32 :=
    length_merkleRoot (length_map_commitment fun _ => Commitment.length_keccak _)
  have memory : (merkleNode "Memory merkle tree:" module.memory.leafCommitment memoryHeight
      0).bytes.length = 32 := length_merkleNode (fun _ => Commitment.length_keccak _) _ _
  refine ⟨{ globals := (variablesRoot module.globals).digest
            size := .ofNat 64 module.memory.content.length
            maxPages := .ofNat 64 module.memory.maxPages.toNat
            memory := _
            tables := _
            functions := _
            extra := module.extraHash
            internals := module.internalsOffset },
    ⟨Commitment.toBytes_digest (length_variablesRoot _), BitVec.toNat_ofNat _ _ |>.trans
      (Nat.mod_eq_of_lt size), (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _),
      Commitment.toBytes_digest memory, Commitment.toBytes_digest tables,
      Commitment.toBytes_digest functions, rfl, rfl⟩, ?_⟩
  refine ((hash (length_variablesRoot module.globals)).bind ((number (size := 8) size).bind
    ((number (size := 8) module.memory.maxPages.isLt).bind ((hash memory).bind ((hash tables).bind
    ((hash functions).bind ((word module.extraHash).bind ((index module.internalsOffset).map
    (f := fun internals => (
      { globals := (variablesRoot module.globals).digest
        size := .ofNat 64 module.memory.content.length
        maxPages := .ofNat 64 module.memory.maxPages.toNat
        memory := _
        tables := _
        functions := _
        extra := module.extraHash
        internals } : ModuleView)))))))))).cast ?_
  unfold Module.encoding Memory.encoding
  simp only [Commitment.bytes_append, List.append_assoc]
  rfl

end Reads

/-! ## The machine and the module in any proof -/

/-- What `compare` checks. -/
theorem compare_eq {shown : Commitment} {expected : Bytes} {proof proof' : Proof}
    (ran : Reading.compare shown expected proof = some ((), proof')) :
    shown.bytes = expected ∧ shown.hashed ⊆ proof'.opened := by
  obtain ⟨⟨_, _⟩, required, noted⟩ := Option.bind_eq_some_iff.mp ran
  cases noted
  refine ⟨?_, List.subset_append_right _ _⟩
  unfold Reading.require at required
  split at required
  · assumption
  · cases required

theorem orRefuse_eq {α : Type} {x : Option α} {a : α} {proof proof' : Proof}
    (ran : Reading.orRefuse x proof = some (a, proof')) : x = some a ∧ proof' = proof := by
  cases x with
  | none => cases ran
  | some _ =>
    cases ran
    exact ⟨rfl, rfl⟩

theorem length_module (view : ModuleView) :
    ("Module:" ++ (word view.globals ++ Commitment.keccak ("Memory:" ++
      (number 8 view.size.toNat ++ number 8 view.maxPages.toNat ++ word view.memory)) ++
      word view.tables ++ word view.functions ++ word view.extra ++
      number 4 view.internals.toNat) : Commitment).bytes.length = 171 := by
  have tag : (Commitment.raw (Chain.asciiBytes "Module:")).bytes.length = 7 := by decide +kernel
  simp only [Commitment.length_append, length_word, length_number, Commitment.length_keccak, tag,
    Nat.reduceAdd]

theorem length_merkleTag : (Chain.asciiBytes "Module merkle tree:").length = 19 := by decide +kernel

/-- A module that is opened in the tree of modules is the one that is there. -/
theorem gives_module {mode : Mode} {state : Running} {root : Hash32} {index : Nat} {module : Module}
    (within : (modulesRoot state.modules).Within mode.strings)
    (same : root.toBytes = (modulesRoot state.modules).bytes)
    (here : state.modules[index]? = some module)
    (size : module.memory.content.length < 2 ^ 64) (few : mode.honest → state.modules.length ≤ 2 ^ 32)
    {proof : Proof} {left : Bytes}
    (honest : mode.honest → proof.rest = (shownModule state.modules index module).bytes ++ left) :
    Gives mode (fun r proof' => r.1.Shows module ∧ r.2 = beside "Module merkle tree:"
        (moduleLeaf state) (Nat.clog 2 state.modules.length) 0 index ∧
        (mode.honest → proof'.rest = left))
      ((do
        let module ← Reading.module
        let path ← openLeaf "Module merkle tree:" index module.commitment root
        return (module, path) : Reading _) proof) := by
  have lengths : ∀ item ∈ state.modules.map Module.commitment, item.bytes.length = 32 :=
    length_map_commitment fun _ => Commitment.length_keccak _
  by_cases mine : mode.honest
  · obtain ⟨view, shows, reads⟩ := Reads.module size
    have eq : leafAt (state.modules.map Module.commitment) index = module.commitment := by
      rw [leafAt, List.getD_eq_getElem?_getD, List.getElem?_map, here]
      rfl
    have low : Nat.clog 2 state.modules.length < 256 := by
      have := Nat.clog_le_of_le_pow (b := 2) (few mine)
      omega
    have reads := reads.bind (text' := _) (next := fun module => do
        let path ← openLeaf "Module merkle tree:" index module.commitment root
        return (module, path))
      ((reads_leaf (tag := "Module merkle tree:") (length_leafAt lengths) low
        (lt_pow_clog (List.getElem?_eq_some_iff.mp here).1) (shown := view.commitment)
        (by rw [eq]; exact shows.commitment)
        (root := root) (by rw [same, modulesRoot, merkleRoot, List.length_map])).map
          (f := fun path => (view, path)))
    obtain ⟨proof', ran, rest⟩ := reads proof left (by
      rw [honest mine]
      unfold shownModule listProof
      rw [List.length_map]
      rfl)
    rw [ran]
    exact fun _ => ⟨shows, rfl, fun _ => rest⟩
  · unfold Gives
    split
    · exact mine
    · rename_i r proof' ran
      intro fair
      obtain ⟨⟨view, proof1⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨path, proof2⟩, opened, ran⟩ := Option.bind_eq_some_iff.mp ran
      cases ran
      obtain ⟨top, folded, equal, among⟩ := openLeaf_eq opened
      obtain ⟨item, found, bytes, held, held', eq⟩ := opened_item (mode.apart mine) (mode.clear mine)
        (fun item h => by
          obtain ⟨module, -, rfl⟩ := List.mem_map.mp h
          refine ⟨_, rfl, ?_⟩
          have memory : module.memory.commitment.bytes.length = 32 := Commitment.length_keccak _
          have tables := length_merkleRoot (tag := "Table merkle tree:")
            (length_map_commitment (items := module.tables) (hash := Table.commitment)
              fun _ => Commitment.length_keccak _)
          have functions := length_merkleRoot (tag := "Function merkle tree:")
            (length_map_commitment (items := module.functions) (hash := Function.commitment)
              fun _ => Commitment.length_keccak _)
          have tag : (Commitment.raw (Chain.asciiBytes "Module:")).bytes.length = 7 := by
            decide +kernel
          unfold Module.encoding
          simp only [Commitment.length_append, length_word, length_number, memory, tables, functions,
            length_variablesRoot, tag, length_merkleTag]
          decide)
        within folded (fair.within mine among) (equal.trans same)
        (by rw [length_module, length_merkleTag]; decide)
        (by decide) (.tagged (tag := "Module:") (by decide))
      rw [List.getElem?_map, here] at found
      cases found
      refine ⟨ModuleView.shows (mode.apart mine) size held held' bytes, ?_, fun h => absurd h mine⟩
      rw [eq, List.length_map]
      rfl

end Blanc.Nitro.Check
