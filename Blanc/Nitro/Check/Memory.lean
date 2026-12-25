import Blanc.Nitro.Check.Cells
import Blanc.Nitro.Check.Current

/-!
# Instructions about memory

`follows_readLeaf`, `follows_writeLeaf` and `follows_deliver` are for every instruction that reads or
replaces a word of memory. `Carried.load` and those after it are the instructions about memory
itself.
-/

namespace Blanc.Nitro.Check

open Jaune

variable {mode : Mode} {context : Context} {supply : Supply} {blobProof : Bytes} {state : Running}
  {module : Module} {extra left : Bytes} {count : Nat}

theorem moduleView_size (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) :
    (moduleView module).size.toNat = module.memory.content.length :=
  (moduleView_shows (standing.memory_lt here)).size

/-- The strings of the memory are known. -/
theorem Standing.cells (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) :
    (cellTree (Check.cells module.memory.content)).Within mode.strings :=
  (standing.running here).content.right.left.left.left.left.right.content.right.right.mono
    mode.own_le

/-- The view of the module after a change of the content of its memory. -/
theorem changed_shows (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) {content : Bytes} {size : BitVec 64}
    {root : Hash32} (length : size.toNat = content.length)
    (same : root.toBytes = (cellTree (Check.cells content)).bytes) :
    ModuleView.Shows { moduleView module with size, memory := root }
      { module with memory := { module.memory with content } } := by
  have shows := moduleView_shows (standing.memory_lt here)
  constructor
  · exact shows.globals
  · exact length
  · rfl
  · rw [cellTree_eq]
    exact same
  · exact shows.tables
  · exact shows.functions
  · rfl
  · rfl

/-- The view of the module after a write to its memory. -/
theorem written_shows (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) {address : Nat} {bytes : Bytes}
    (fits : address + bytes.length ≤ module.memory.content.length) :
    ModuleView.Shows { moduleView module with
        memory := (cellTree (Check.cells (written module.memory.content address bytes))).digest }
      { module with memory :=
        { module.memory with content := written module.memory.content address bytes } } :=
  changed_shows standing here ((moduleView_size standing here).trans (length_written fits).symm)
    (Commitment.toBytes_digest (length_cellTree _))

/-! ## Words -/

theorem readWord_eq {memory : Memory} {address : Nat} : memory.readWord address =
    if memory.content.length < address + 32 ∨ address % 32 ≠ 0 then none
    else some (cells memory.content (address / 32)) := by
  unfold Memory.readWord Memory.read
  by_cases aligned : address % 32 = 0
  · rw [ite_eq_left aligned]
    by_cases fits : address + 32 ≤ memory.content.length
    · rw [ite_eq_left fits, ite_eq_right (by omega), cells_word aligned fits]
    · rw [ite_eq_right fits, ite_eq_left (by omega)]
  · rw [ite_eq_right aligned, ite_eq_left (.inr aligned)]

/-- The word at an address, with its path, or both fail. -/
theorem follows_readLeaf {α β : Type} {address : Nat} {next : Bytes × List Hash32 → Run α}
    {next' : Bytes → Execution β} {good : α → β → Shown → Running → Prop}
    (standing : Standing mode state) (here : state.modules[state.pc.module.toNat]? = some module)
    (shown : mode.honest → extra = (module.memory.shownWord address).bytes ++ left)
    (rest : ∀ content, module.memory.readWord address = some content →
      Follows mode (Popped mode state left count)
        (next (content, cellPath (cells module.memory.content) (address / 32))) (next' content) good)
    (grows : ∀ a, Run.Grows (next a)) :
    Follows mode (Popped mode state extra count) (readLeaf address >>= next)
      (Execution.orFail (module.memory.readWord address) >>= next') good := by
  unfold readLeaf requireLeaf
  rw [bind_assoc, bind_assoc]
  refine follows_module_known here (fun _ _ h => h) ?_
  rw [moduleView_size standing here]
  unfold Memory.shownWord at shown
  rw [readWord_eq] at shown rest ⊢
  by_cases out : module.memory.content.length < address + 32 ∨ address % 32 ≠ 0
  · rw [ite_eq_left out, ite_eq_left out]
    exact .fail fun _ _ h => h.stands.view
  · rw [ite_eq_right out] at shown rest ⊢
    rw [ite_eq_right out, pure_bind, bind_assoc]
    refine follows_module_known here (fun _ _ h => h) ?_
    have le := standing.memory_le here
    have height : 2 ^ memoryHeight = 134217728 := rfl
    refine (follows_read (fact := fun _ => True) _ (fun proof honest => ?_)
      ((rest _ rfl).weaken (fun _ _ h => h.1) fun _ _ _ _ h => h) grows).weaken
      (fun _ _ h => ⟨h, trivial⟩) fun _ _ _ _ h => h
    refine yields_leaf (length_cells _) (Commitment.toBytes_digest (length_cellTree _))
      (fun _ => standing.cells here) (by omega) fun mine => ?_
    rw [honest mine, shown mine]
    rfl

/-- A piece of a word is written over its start. -/
theorem follows_writeLeaf {address : Nat} {content piece new : Bytes}
    (standing : Standing mode state) (here : state.modules[state.pc.module.toNat]? = some module)
    (word : module.memory.readWord address = some content) (short : piece.length ≤ 32)
    (whole : new = piece ++ content.drop piece.length) :
    Follows mode (Popped mode state left count)
      (writeLeaf address new (cellPath (cells module.memory.content) (address / 32)))
      (Execution.orFail (module.memory.write address piece) >>= fun memory =>
        Execution.setModule { module with memory }) fun _ _ => Stands := by
  subst whole
  rw [readWord_eq] at word
  split at word
  · cases word
  rename_i inside
  cases word
  have fits : address + piece.length ≤ module.memory.content.length := by omega
  have le := standing.memory_le here
  have height : 2 ^ memoryHeight = 134217728 := rfl
  have write : module.memory.write address piece =
      some { module.memory with content := written module.memory.content address piece } :=
    ite_eq_left fits
  rw [write]
  have new := cells_written_first fits
  rw [show address % 32 = 0 by omega, List.take_zero, List.nil_append, Nat.zero_add,
    List.take_of_length_le (by omega)] at new
  rw [new]
  unfold writeLeaf
  refine (follows_read (fact := fun _ => True) (left := left)
    (cellTree (cells (written module.memory.content address piece))).digest (fun proof honest => ?_)
      ?_ fun _ => ?_).weaken
    (fun _ _ h => ⟨h, trivial⟩) fun _ _ _ _ h => h
  · have := gives_putLeaf (mode := mode) (words := cells module.memory.content)
      (changed := cells (written module.memory.content address piece)) (position := address / 32)
      (by omega) (fun other h => cells_written_other fits (by omega)) (fun _ => standing.cells here)
      honest
    revert this
    generalize Reading.putLeaf _ _ _ proof = ran
    intro this
    cases ran with
    | none => exact this
    | some r => exact fun fair => ⟨(this fair).1, (this fair).2.1⟩
  · refine follows_module_known here (fun _ _ h => h.1) ?_
    exact (follows_setModule (written_shows standing here fits)).weaken
      (fun _ _ h => h.1.stands) fun _ _ _ _ h => h
  · run_grows

/-- The end of an instruction that reads something into memory. -/
theorem follows_deliver {address : Nat} {content piece : Bytes}
    (standing : Standing mode state) (here : state.modules[state.pc.module.toNat]? = some module)
    (word : module.memory.readWord address = some content) (short : piece.length ≤ 32) :
    Follows mode (Popped mode state left count)
      (deliver address content piece (cellPath (cells module.memory.content) (address / 32)))
      (Execution.deliver address piece) Done := by
  unfold deliver Execution.deliver
  refine follows_module (fun _ _ h => h) fun module' here' => ?_
  cases here.symm.trans here'
  have := (follows_writeLeaf (left := left) (count := count) standing here word short rfl).bind
    (next := fun _ => push (raw (.i32 (.ofNat 32 piece.length))))
    (next' := fun _ => Execution.push (.i32 (.ofNat 32 piece.length)))
    (fun _ _ => follows_push_done (fun _ _ h => h) rfl) fun _ => .push
  rwa [bind_assoc] at this

/-! ## The instructions -/

theorem load_size (operation : Load) : 1 ≤ operation.size ∧ operation.size ≤ 32 := by
  cases operation <;> decide

theorem store_size (operation : Store) : 1 ≤ storeSize operation ∧ storeSize operation ≤ 32 := by
  cases operation <;> decide

theorem length_littleEndian (size value : Nat) : (littleEndian size value).length = size := by
  rw [littleEndian, List.length_reverse, length_bigEndian]

/-- What a write puts into memory. -/
theorem store_bytes {operation : Store} {value : Value} {bytes : Bytes}
    (h : operation.bytes value = some bytes) :
    (raw value).type.toNat = (storeType operation).number ∧
      bytes = littleEndian (storeSize operation) (raw value).content.toNat := by
  rw [raw_content]
  cases operation <;> cases value <;> cases h <;> exact ⟨rfl, rfl⟩

namespace Carried

theorem load (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) (operation : Load)
    (offset : BitVec 64) :
    Carried mode context supply blobProof state module (.load operation offset) := by
  refine ⟨.load operation, by cases operation <;> rfl,
    (follows_popInteger (by decide) .w32).bind (fun base base' => ?_) fun _ => by run_grows⟩
  refine .assume (fact := base = base' ∧ state.active.values[0]? = some (.i32 base'))
    (fun _ _ h => ⟨h.1, h.2.1⟩) fun ⟨same, top⟩ => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 1) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  have size := load_size operation
  have small := base.isLt
  have small' := offset.isLt
  dsimp only
  rw [show (Instruction.load operation offset).argument.digest.toNat = offset.toNat from
    long_digest offset]
  refine .require (fun _ => by change _ < 2 ^ 32 at small; omega) fun _ => ?_
  refine follows_module_known here (fun _ _ h => h) ?_
  refine follows_module (fun _ _ h => h) fun module' here' => ?_
  cases here.symm.trans here'
  rw [moduleView_size standing here]
  unfold Memory.read
  by_cases fits : offset.toNat + base.toNat + operation.size ≤ module.memory.content.length
  · rw [ite_eq_left fits, ite_eq_right (Nat.not_lt_of_le fits)]
    refine (follows_read (fact := fun _ => True) (left := []) (module.memory.content.extract
      (offset.toNat + base.toNat) (offset.toNat + base.toNat + operation.size))
      (fun proof honest => ?_)
      ((follows_push_done Popped.stands_all rfl).weaken (fun _ _ h => h.1) fun _ _ _ _ h => h)
        fun _ => .push).weaken (fun _ _ h => ⟨h, trivial⟩) fun _ _ _ _ h => h
    refine yields_memory size.1 size.2 fits (standing.memory_le here) (standing.cells here)
      fun mine => ?_
    rw [honest mine, List.append_nil]
    unfold Instruction.shown
    dsimp only
    rw [integerAt_eq top]
  · rw [ite_eq_right fits, ite_eq_left (Nat.lt_of_not_le fits)]
    exact .fail fun _ _ h => h.stands.view

theorem store (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) (operation : Store)
    (offset : BitVec 64) :
    Carried mode context supply blobProof state module (.store operation offset) := by
  refine ⟨.store operation, by cases operation <;> rfl,
    (follows_pop (by decide)).bind (fun value value' => ?_) fun _ => by run_grows⟩
  refine .assume (fact := value = raw value' ∧ state.active.values[0]? = some value')
    (fun _ _ h => ⟨h.1, h.2.1⟩) fun ⟨same, top⟩ => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 1) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  refine .orInvalid fun bytes made => ?_
  obtain ⟨type, rfl⟩ := store_bytes made
  refine .require (fun _ => type) fun _ => ?_
  refine (follows_popInteger (by decide) .w32).bind (fun base base' => ?_) fun _ => by run_grows
  refine .assume (fact := base = base' ∧ state.active.values[1]? = some (.i32 base'))
    (fun _ _ h => ⟨h.1, h.2.1⟩) fun ⟨same, second⟩ => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 2) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  have size := store_size operation
  have small := base.isLt
  have small' := offset.isLt
  have length := length_littleEndian (storeSize operation) (raw value').content.toNat
  dsimp only
  rw [show (Instruction.store operation offset).argument.digest.toNat = offset.toNat from
    long_digest offset]
  refine .require (fun _ => by change _ < 2 ^ 32 at small; omega) fun _ => ?_
  refine follows_module_known here (fun _ _ h => h) ?_
  refine follows_module (fun _ _ h => h) fun module' here' => ?_
  cases here.symm.trans here'
  rw [moduleView_size standing here]
  unfold Memory.write
  dsimp only
  rw [length]
  by_cases fits : offset.toNat + base.toNat + storeSize operation ≤ module.memory.content.length
  · rw [ite_eq_left fits, ite_eq_right (Nat.not_lt_of_le fits)]
    refine (follows_read (fact := fun _ => True) (left := [])
      (cellTree (cells (written module.memory.content (offset.toNat + base.toNat)
        (littleEndian (storeSize operation) (raw value').content.toNat)))).digest
      (fun proof honest => ?_) ?_ fun _ => ?_).weaken
      (fun _ _ h => ⟨h, trivial⟩) fun _ _ _ _ h => h
    · refine yields_write (by omega) (by omega) (by omega) (standing.memory_le here)
        (standing.cells here) fun mine => ?_
      rw [honest mine, List.append_nil]
      unfold Instruction.shown
      dsimp only
      rw [integerAt_eq second, List.head?_eq_getElem?, top, Option.bind_some, made, Option.getD_some]
      unfold Memory.write
      dsimp only
      rw [length, ite_eq_left fits]
      unfold written
      rw [length]
      rfl
    · have shows := written_shows standing here (address := offset.toNat + base.toNat)
        (bytes := littleEndian (storeSize operation) (raw value').content.toNat) (by omega)
      have := (follows_setModule (mode := mode) shows).weaken
        (before' := fun shown now => Popped mode state [] 2 shown now ∧ True)
        (weaker := Done) (fun _ _ h => h.1.stands) fun _ _ _ _ h => h.view
      unfold written at this ⊢
      rw [length] at this ⊢
      exact this
    · run_grows
  · rw [ite_eq_right fits, ite_eq_left (Nat.lt_of_not_le fits)]
    exact .fail fun _ _ h => h.stands.view

theorem memory_size (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) :
    Carried mode context supply blobProof state module .memory_size := by
  refine ⟨.memory_size, rfl, follows_module_known here (fun _ _ h => h) ?_⟩
  refine follows_module (fun _ _ h => h) fun module' here' => ?_
  cases here.symm.trans here'
  refine follows_push_done Popped.stands_all ?_
  unfold ModuleView.pages
  rw [moduleView_size standing here]
  rfl

theorem memory_grow (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) :
    Carried mode context supply blobProof state module .memory_grow := by
  refine ⟨.memory_grow, rfl,
    (follows_popInteger (by decide) .w32).bind (fun added added' => ?_) fun _ => by run_grows⟩
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 1) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  refine follows_module_known here (fun _ _ h => h) ?_
  refine follows_module (fun _ _ h => h) fun module' here' => ?_
  cases here.symm.trans here'
  obtain ⟨whole, few, most⟩ := (standing.modules _ (List.mem_of_getElem? here)).memory
  have pages : (moduleView module).pages = .ofNat 32 module.memory.pages := by
    unfold ModuleView.pages
    rw [moduleView_size standing here]
    rfl
  have number : (moduleView module).pages.toNat = module.memory.pages := by
    rw [pages, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have length : module.memory.pages * pageSize = module.memory.content.length :=
    Nat.div_mul_cancel whole
  dsimp only
  rw [number, pages]
  show Follows _ _ (if module.memory.pages + added.toNat ≤ module.memory.maxPages.toNat then _ else _)
    _ _
  split
  · have shows : ModuleView.Shows { moduleView module with
          size := .ofNat 64 ((module.memory.pages + added.toNat) * pageSize) }
        { module with memory := { module.memory with
          content := module.memory.content ++ List.replicate (added.toNat * pageSize) 0 } } :=
      changed_shows standing here (by
          have size : pageSize = 65536 := rfl
          rw [size] at length ⊢
          rw [List.length_append, List.length_replicate, ← length, ← Nat.add_mul,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        ((Commitment.toBytes_digest (length_cellTree _)).trans (by rw [cells_zeros]; rfl))
    exact ((follows_setModule shows).bind (fun _ _ => follows_push_done (fun _ _ h => h) rfl)
      fun _ => .push).weaken Popped.stands_all fun _ _ _ _ h => h
  · exact follows_push_done Popped.stands_all rfl

end Carried

end Blanc.Nitro.Check
