import Blanc.Nitro.Check.Grow
import Blanc.Nitro.Check.ListEnd
import Blanc.Nitro.Check.Memory
import Blanc.Nitro.Check.Rules

/-!
# Adding and removing a module
-/

namespace Blanc.Nitro.Check

open Jaune

variable {mode : Mode} {context : Context} {supply : Supply} {blobProof : Bytes} {state : Running}
  {module : Module} {modules : List Module}

/-! ## The last module -/

/-- A module is not hashed from as many bytes as a node of the tree of modules. -/
theorem module_kinds (modules : List Module) : ∀ item ∈ modules.map Module.commitment, ∃ content,
    item = .keccak content ∧
      content.bytes.length ≠ (Chain.asciiBytes "Module merkle tree:").length + 64 := by
  intro item h
  obtain ⟨module, -, rfl⟩ := List.mem_map.mp h
  refine ⟨_, rfl, ?_⟩
  have memory : module.memory.commitment.bytes.length = 32 := Commitment.length_keccak _
  have tables := length_merkleRoot (tag := "Table merkle tree:")
    (length_map_commitment (items := module.tables) (hash := Table.commitment)
      fun _ => Commitment.length_keccak _)
  have functions := length_merkleRoot (tag := "Function merkle tree:")
    (length_map_commitment (items := module.functions) (hash := Function.commitment)
      fun _ => Commitment.length_keccak _)
  have tag : (Commitment.raw (Chain.asciiBytes "Module:")).bytes.length = 7 := by decide +kernel
  unfold Module.encoding
  simp only [Commitment.length_append, length_word, length_number, memory, tables, functions,
    length_variablesRoot, tag, length_merkleTag]
  decide

/-- An opening of an empty place in the tree over a list shows that the list is shorter. -/
theorem opened_empty {strings : Bytes → Prop} (apart : NoCollision strings)
    (clear : NoZero strings) {tag : String} {items : List Commitment}
    (kinds : ∀ item ∈ items, ∃ content, item = .keccak content ∧
      content.bytes.length ≠ (Chain.asciiBytes tag).length + 64)
    (tree : (merkleRoot tag items).Within strings) {top : Commitment} {index : Nat}
    {path : List Hash32} (folded : fold tag index zeroHash path = some top)
    (within : top.Within strings) (same : top.bytes = (merkleRoot tag items).bytes)
    (nodeTag : tag ∈ zeroTags) (leaf : ∀ content, Commitment.keccak content ∈ items →
      ZeroInput content.bytes) :
    items.length ≤ index ∧ path = beside tag (leafAt items) (Nat.clog 2 items.length) 0 index := by
  have held : ∀ {index item}, items[index]? = some item →
      leafAt items index = item ∧ item.Within strings := fun {index item} h => by
    have eq : leafAt items index = item := by
      rw [leafAt, List.getD_eq_getElem?_getD, h]
      rfl
    have := merkleNode_within (height := 0) (count := Nat.clog 2 items.length) (index := 0)
      (by rwa [Nat.zero_add]) index (lt_pow_clog (List.getElem?_eq_some_iff.mp h).1)
    rw [Nat.mul_zero, Nat.zero_add] at this
    exact ⟨eq, eq ▸ this⟩
  obtain ⟨-, here, eq⟩ := fold_opens apart tree (length_leafAt fun item h => by
      obtain ⟨content, rfl, -⟩ := kinds item h
      exact Commitment.length_keccak _) (fun index _ => by
    cases h : items[index]? with
    | none =>
      rw [leafAt_ge (List.getElem?_eq_none_iff.mp h)]
      exact noNode_zeroHash clear nodeTag
    | some item =>
      obtain ⟨eq, within⟩ := held h
      obtain ⟨content, rfl, kind⟩ := kinds item (List.mem_of_getElem? h)
      rw [eq]
      exact noNode_keccak apart within kind) folded within rfl (noNode_zeroHash clear nodeTag) same
  refine ⟨Nat.le_of_not_lt fun small => ?_, eq⟩
  have there := List.getElem?_eq_getElem small
  obtain ⟨eq, within⟩ := held there
  obtain ⟨content, isHash, -⟩ := kinds _ (List.mem_of_getElem? there)
  rw [eq, isHash] at here
  rw [isHash] at within
  have marker := leaf content (isHash ▸ List.mem_of_getElem? there)
  exact clear.ne_zero within marker (here.symm.trans zeroHash_bytes)

/-- The hashes next to the path to a module. -/
def modulePath (modules : List Module) (index : Nat) : List Hash32 :=
  beside "Module merkle tree:" (leafAt (modules.map Module.commitment)) (Nat.clog 2 modules.length) 0
    index

/-- What is read about the end of the list of modules. -/
def moduleEnd (modules : List Module) : Nat × List Hash32 × Option (List Hash32) :=
  (modules.length - 1, modulePath modules (modules.length - 1),
    if 2 ^ Nat.clog 2 modules.length = modules.length then none
    else some (modulePath modules modules.length))

/-- The programs read the end of the list of modules. -/
theorem yields_last {root : Hash32} (within : (modulesRoot modules).Within mode.strings)
    (same : root.toBytes = (modulesRoot modules).bytes) (some : modules ≠ [])
    (few : mode.honest → modules.length ≤ 2 ^ 32)
    (sizes : mode.honest → ∀ module ∈ modules, module.memory.content.length < 2 ^ 64)
    {proof : Proof} {left : Bytes}
    (honest : mode.honest → proof.rest = (shownLastModule modules).bytes ++ left) :
    Yields mode (moduleEnd modules) left (Reading.last root proof) := by
  have there : 0 < modules.length := List.length_pos_iff.mpr some
  have lengths : ∀ item ∈ modules.map Module.commitment, item.bytes.length = 32 :=
    length_map_commitment fun _ => Commitment.length_keccak _
  have root_eq : modulesRoot modules = merkleNode "Module merkle tree:"
      (leafAt (modules.map Module.commitment)) (Nat.clog 2 modules.length) 0 := by
    rw [modulesRoot, merkleRoot, List.length_map]
  by_cases mine : mode.honest
  · have few := few mine
    obtain ⟨module, last⟩ : ∃ module, modules.getLast? = .some module :=
      ⟨_, List.getLast?_eq_getLast_of_ne_nil some⟩
    obtain ⟨view, shows, reads⟩ := Reads.module (sizes mine module (List.mem_of_getLast? last))
    have eq : leafAt (modules.map Module.commitment) (modules.length - 1) = module.commitment := by
      rw [List.getLast?_eq_getElem?] at last
      rw [leafAt, List.getD_eq_getElem?_getD, List.getElem?_map, last]
      rfl
    have low : Nat.clog 2 modules.length < 256 := by
      have := Nat.clog_le_of_le_pow (b := 2) few
      omega
    have first := reads_leaf (tag := "Module merkle tree:") (length_leafAt lengths) low
      (lt_pow_clog (Nat.sub_lt there Nat.one_pos)) (shown := view.commitment)
      (by rw [eq]; exact shows.commitment) (root := root) (by rw [same, root_eq])
    have step := reads.bind (next := fun shown => do
        let last ← Reading.number 4
        let path ← openLeaf "Module merkle tree:" last shown.commitment root
        if powerOfTwo (last + 1) then
          Reading.require (2 ^ path.length = last + 1)
          return (last, path, none)
        let next ← openLeaf "Module merkle tree:" (last + 1) zeroHash root
        return (last, path, .some next)) (b := moduleEnd modules)
      ((Reads.number (size := 4) (value := modules.length - 1) (by omega)).bind (first.bind
        (text' := if 2 ^ Nat.clog 2 modules.length = modules.length then []
          else (listProof "Module merkle tree:" (modules.map Module.commitment)
            modules.length).bytes) ?_))
    · obtain ⟨proof', ran, rest⟩ := step proof left (by
        rw [honest mine]
        unfold shownLastModule listProof
        rw [last, List.length_map]
        dsimp only
        simp only [Commitment.bytes_append, List.append_assoc]
        split <;> rfl)
      have ran : Reading.last root proof = _ := ran
      rw [ran]
      exact fun _ => ⟨rfl, fun _ => rest⟩
    · unfold moduleEnd
      rw [Nat.sub_add_cancel there, length_beside]
      by_cases full : 2 ^ Nat.clog 2 modules.length = modules.length
      · rw [ite_eq_left (powerOfTwo_iff.mpr full), ite_eq_left full, ite_eq_left full]
        exact (Reads.require full).bind (text' := []) (.pure _)
      · rw [ite_eq_right (mt powerOfTwo_iff.mp full), ite_eq_right full, ite_eq_right full]
        have small : modules.length < 2 ^ Nat.clog 2 modules.length :=
          Nat.lt_of_le_of_ne (Nat.le_pow_clog (by decide) _) (Ne.symm full)
        have second := reads_leaf (tag := "Module merkle tree:") (length_leafAt lengths) low small
          (shown := zeroHash) (by rw [leafAt_ge (by rw [List.length_map])]) (root := root)
          (by rw [same, root_eq])
        unfold listProof
        rw [List.length_map]
        exact second.map
  · cases ran : Reading.last root proof with
    | none => exact mine
    | some r =>
      obtain ⟨read, proof'⟩ := r
      intro fair
      refine ⟨?_, fun h => absurd h mine⟩
      obtain ⟨⟨view, proof1⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨last, proof2⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨path, proof3⟩, opened, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨top, folded, equal, among⟩ := openLeaf_eq opened
      have conclude : proof3.Kept proof' → last < modules.length ∧
          path = modulePath modules last := fun grown => by
        obtain ⟨item, found, -, -, -, eq⟩ := opened_item (mode.apart mine) (mode.clear mine)
          (module_kinds modules) within folded
          (fair.within mine fun _ h => grown.opened (among h)) (equal.trans same)
          (by rw [length_module, length_merkleTag]; decide)
          (by decide) (.tagged (tag := "Module:") (by decide))
        have small := (List.getElem?_eq_some_iff.mp found).1
        rw [List.length_map] at small eq
        exact ⟨small, eq⟩
      dsimp only at ran
      split at ran
      · rename_i power
        obtain ⟨⟨_, proof4⟩, required, ran⟩ := Option.bind_eq_some_iff.mp ran
        cases ran
        unfold Reading.require at required
        split at required
        · rename_i full
          cases required
          obtain ⟨small, rfl⟩ := conclude (.refl _)
          rw [modulePath, length_beside] at full
          have := Nat.le_pow_clog (b := 2) (by decide) modules.length
          obtain rfl : last = modules.length - 1 := by omega
          rw [moduleEnd, ite_eq_left (by omega)]
        · cases required
      · rename_i power
        obtain ⟨⟨next, proof4⟩, opened', ran⟩ := Option.bind_eq_some_iff.mp ran
        cases ran
        obtain ⟨small, rfl⟩ := conclude (Reading.Grows.openLeaf _ _ _ opened')
        obtain ⟨top', folded', equal', among'⟩ := openLeaf_eq opened'
        obtain ⟨big, eq⟩ := opened_empty (mode.apart mine) (mode.clear mine) (module_kinds modules) within
          folded' (fair.within mine among') (equal'.trans same) (by decide) (by
            intro content mem
            obtain ⟨module, _, same⟩ := List.mem_map.mp mem
            cases same
            exact .tagged (tag := "Module:") (by decide))
        rw [List.length_map] at big eq
        obtain rfl : last = modules.length - 1 := by omega
        rw [Nat.sub_add_cancel there] at power eq
        rw [moduleEnd, ite_eq_right (mt powerOfTwo_iff.mpr power), eq]
        rfl

/-! ## Removing a module -/

/-- A view of a machine with another list of modules. -/
theorem View.Shows.withModules {view : View} (h : view.Shows state) {root : Hash32}
    (same : root.toBytes = (modulesRoot modules).bytes) :
    View.Shows { view with modules := root } { state with modules } :=
  { h with
    modules := same
    otherValues := ⟨h.otherValues.inactive, h.otherValues.rest⟩
    otherFrames := ⟨h.otherFrames.inactive, h.otherFrames.rest⟩ }

theorem Standing.modules_within (h : Standing mode state) :
    (modulesRoot state.modules).Within mode.strings := h.rest.right.mono mode.own_le

/-- The size of a memory fits in the 8 bytes that it is hashed in. -/
theorem Standing.memories_lt (h : Standing mode state) :
    ∀ module ∈ state.modules, module.memory.content.length < 2 ^ 64 := by
  intro module here
  obtain ⟨⟨pages, whole⟩, few, small⟩ := (h.modules module here).memory
  unfold Memory.pages at few
  rw [whole] at few ⊢
  unfold pageSize at few ⊢
  omega

/-- There is a module, since one is running. -/
theorem Popped.some_module {extra : Bytes} {count : Nat} {shown : Shown} {now : Running}
    (h : Popped mode state extra count shown now) : state.modules ≠ [] := by
  obtain ⟨module, here, -⟩ := h.stands.module
  intro none
  rw [h.state, popped, modules_withActive, none] at here
  cases here

theorem Carried.unlink_module (standing : Standing mode state) :
    Carried mode context supply blobProof state module .unlink_module := by
  refine ⟨.unlink_module, rfl, .assume (fun _ _ h => h.some_module) fun some =>
    follows_start standing fun shown shows => .get (fun _ _ h => h.2.1)
      (.getRule (fun _ _ h => h.2.2) ?_)⟩
  refine Follows.weaken (before := fun shown' state' => Popped mode state
    (shownLastModule state.modules).bytes 0 shown' state' ∧ shown'.view = shown.view) ?_
    (fun _ _ h => ⟨h.1, congrArg Shown.view h.2.1⟩) fun _ _ _ _ h => h
  refine follows_read (fact := (· = shown.view)) (left := []) (moduleEnd state.modules)
    (fun proof honest => yields_last standing.modules_within shows.modules some
      (fun mine => (standing.sizes mine).1) (fun _ => standing.memories_lt)
      fun mine => (honest mine).trans (List.append_nil _).symm) ?_
      fun _ => by run_grows
  obtain ⟨front, last, eq⟩ := (List.eq_nil_or_concat state.modules).resolve_left some
  rw [List.concat_eq_append] at eq
  have lengths : ∀ item ∈ front.map Module.commitment ++ [last.commitment],
      item.bytes.length = 32 := by
    intro item h
    rw [← List.map_singleton (f := Module.commitment), ← List.map_append] at h
    exact length_map_commitment (fun _ => Commitment.length_keccak _) item h
  have path_eq : (moduleEnd state.modules).2.1 = beside "Module merkle tree:"
      (leafAt (front.map Module.commitment ++ [last.commitment]))
      (Nat.clog 2 (front.map Module.commitment ++ [last.commitment]).length) 0
      (front.map Module.commitment).length := by
    rw [moduleEnd, modulePath, eq, List.map_append, List.length_append, List.length_append,
      List.length_map]
    rfl
  have count_eq : (moduleEnd state.modules).1 = (front.map Module.commitment).length := by
    rw [moduleEnd, eq, List.length_append, List.length_map]
    rfl
  have done : ∀ {root : Hash32}, root.toBytes = (modulesRoot front).bytes →
      Follows mode (fun shown' state' => Popped mode state [] 0 shown' state' ∧
        shown'.view = shown.view) (modifyView fun view => { view with modules := root })
        (MonadStateOf.set { state with modules := state.modules.dropLast }) Done := fun same =>
    .set fun shown' state' h => by
      rw [h.2]
      refine shows.withModules ?_
      rw [eq, List.dropLast_concat]
      exact same
  dsimp only
  rw [path_eq, count_eq]
  refine .iteRun (fun power => ?_) fun power => ?_
  · obtain ⟨root, found, same⟩ := getLast_remove (tag := "Module merkle tree:")
      (powerOfTwo_iff.mp power) lengths
    refine .orRefuse (fun _ => ne_none found) fun _ made => ?_
    cases found.symm.trans made
    exact done same
  · obtain ⟨root, folded, same⟩ := fold_remove (tag := "Module merkle tree:")
      (mt powerOfTwo_iff.mpr power) lengths
    refine .orRefuse (fun _ => ne_none folded) fun _ made => ?_
    cases folded.symm.trans made
    refine follows_folded (fact := (· = shown.view)) ?_ fun _ => by run_grows
    exact done ((Commitment.toBytes_digest (same ▸ length_modulesRoot front)).trans same)

/-! ## Adding a module -/

/-- What both do to add a module, once its commitment has been read from memory. -/
theorem follows_link (standing : Standing mode state) {linked : Module} {added : Hash32}
    (same : added.toBytes = linked.commitment.bytes) {count : Nat} :
    Follows mode (Popped mode state (shownLastModule state.modules).bytes count)
      (do
        let root := (← get).view.modules
        let (last, path, next) ← read (.last root)
        let modules ← match next with
          | none => do
            read (.folded path.length)
            pure (growTree root path.length added 0)
          | some path => do
            let root ← orRefuse (fold "Module merkle tree:" (last + 1) (word added) path)
            read (.folded path.length)
            pure root.digest
        modifyView fun view => { view with modules }
        push (if last + 1 = 2 ^ 32 then ⟨0, context.full⟩ else raw (.i32 (.ofNat 32 (last + 1)))))
      (do
        let state ← get
        let count := state.modules.length
        if 2 ^ 32 ≤ count then Execution.invalid
        set { state with modules := state.modules ++ [linked] }
        Execution.push (.i32 (.ofNat 32 count))) Done := by
  refine .assume (fun _ _ h => h.some_module) fun some => .named fun shown now h =>
    .get (fun _ _ h => h.2.1) (.getRule (fun _ _ h => h.2.2) ?_)
  have modules_eq : now.modules = state.modules := by rw [h.state, popped, modules_withActive]
  have there : state.modules.length - 1 + 1 = state.modules.length :=
    Nat.sub_add_cancel (List.length_pos_iff.mpr some)
  have shows := h.stands.view.modules
  rw [modules_eq] at shows
  refine Follows.weaken (before := fun shown' state' => (Popped mode state
    (shownLastModule state.modules).bytes count shown' state') ∧ shown'.view = shown.view) ?_
    (fun _ _ h => ⟨h.1, congrArg Shown.view h.2.1⟩) fun _ _ _ _ h => h
  refine follows_read (fact := (· = shown.view)) (left := []) (moduleEnd state.modules)
    (fun proof honest => yields_last standing.modules_within shows some
      (fun mine => (standing.sizes mine).1) (fun _ => standing.memories_lt)
      fun mine => (honest mine).trans (List.append_nil _).symm) ?_
      fun _ => by run_grows
  have lengths : ∀ item ∈ state.modules.map Module.commitment, item.bytes.length = 32 :=
    length_map_commitment fun _ => Commitment.length_keccak _
  have list_eq : modulesRoot (state.modules ++ [linked]) = merkleRoot "Module merkle tree:"
      (state.modules.map Module.commitment ++ [linked.commitment]) := by
    rw [modulesRoot, List.map_append, List.map_singleton]
  have count_eq : (state.modules.map Module.commitment).length = state.modules.length :=
    List.length_map _
  dsimp only
  refine .iteRule (fun _ => fun _ _ _ _ _ none => nomatch none) fun room => ?_
  have done : ∀ {root : Hash32}, root.toBytes = (modulesRoot (state.modules ++ [linked])).bytes →
      Follows mode (fun shown' state' => Popped mode state [] count shown' state' ∧
          shown'.view = shown.view)
        (modifyView (fun view => { view with modules := root }) >>= fun _ =>
          push (if state.modules.length = 2 ^ 32 then ⟨0, context.full⟩
            else raw (.i32 (.ofNat 32 state.modules.length))))
        (MonadStateOf.set { now with modules := now.modules ++ [linked] } >>= fun _ =>
          Execution.push (.i32 (.ofNat 32 now.modules.length))) Done := fun {root} same => by
    refine Follows.bind (good := fun _ _ shown state => shown.view.Shows state)
      (.set fun shown' state' h' => ?_) (fun _ _ => follows_push_view (fun _ _ h => h) ?_)
      fun _ => .push
    · rw [h'.2]
      exact h.stands.view.withModules (by rw [modules_eq]; exact same)
    · rw [modules_eq] at room ⊢
      exact ite_eq_right fun full => room full.ge
  rw [moduleEnd]
  by_cases full : 2 ^ Nat.clog 2 state.modules.length = state.modules.length
  · rw [ite_eq_left full]
    dsimp only
    rw [there]
    refine follows_folded (fact := (· = shown.view)) ?_ fun _ => by run_grows
    refine done ?_
    rw [list_eq, modulePath, length_beside]
    exact growTree_append (count_eq.trans full.symm) shows same
  · rw [ite_eq_right full]
    dsimp only
    rw [there]
    obtain ⟨root, folded, equal⟩ := fold_append (tag := "Module merkle tree:")
      (new := linked.commitment) (by rw [count_eq]; exact full) lengths (shown := word added) same
    rw [count_eq] at folded
    refine .orRefuse (fun _ => ne_none folded) fun _ made => ?_
    cases folded.symm.trans made
    refine follows_folded (fact := (· = shown.view)) ?_ fun _ => by run_grows
    exact done ((Commitment.toBytes_digest (equal ▸ list_eq ▸ length_modulesRoot _)).trans
      (equal.trans (by rw [list_eq])))

theorem length_readWord {memory : Memory} {address : Nat} {content : Bytes}
    (word : memory.readWord address = some content) : content.length = 32 := by
  rw [readWord_eq] at word
  split at word
  · cases word
  · cases word
    exact length_cells _ _

theorem Carried.link_module {module : Module} (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) :
    Carried mode context supply blobProof state module .link_module := by
  refine ⟨.link_module, rfl,
    (follows_popInteger (by decide) .w32).bind (fun address address' => ?_) fun _ => by run_grows⟩
  refine .assume (fact := address = address' ∧ state.active.values[0]? = some (.i32 address'))
    (fun _ _ h => ⟨h.1, h.2.1⟩) fun ⟨same, top⟩ => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 1) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  refine follows_module (fun _ _ h => h) fun module' here' => ?_
  cases here.symm.trans here'
  refine follows_readLeaf (left := (shownLastModule state.modules).bytes) standing here
    (fun _ => ?_) (fun content word => ?_) fun _ => by run_grows
  · unfold Instruction.shown
    dsimp only
    rw [integerAt_eq top]
    rfl
  · cases supply with
    | module linked =>
      refine .iteRule (fun _ => .invalid) fun equal => ?_
      refine follows_link standing (linked := linked) ?_
      rw [← not_not.mp equal]
      exact Commitment.toBytes_digest (Commitment.length_keccak _)
    | _ => exact .invalid

end Blanc.Nitro.Check
