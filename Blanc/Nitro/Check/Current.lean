import Blanc.Nitro.Check.Parse
import Blanc.Nitro.Check.Grow

/-!
# The module that runs

What the programs know of the module, and `follows_setModule`: after a change of the module they
work out the root of the changed list of modules. `Carried.global_get` and `Carried.global_set` are
about the global variables.
-/

namespace Blanc.Nitro.Check

open Jaune

/-- The one view that shows a module. -/
def moduleView (module : Module) : ModuleView where
  globals := (variablesRoot module.globals).digest
  size := .ofNat 64 module.memory.content.length
  maxPages := module.memory.maxPages
  memory := (merkleNode "Memory merkle tree:" module.memory.leafCommitment memoryHeight 0).digest
  tables := (merkleRoot "Table merkle tree:" (module.tables.map Table.commitment)).digest
  functions := (merkleRoot "Function merkle tree:" (module.functions.map Function.commitment)).digest
  extra := module.extraHash
  internals := module.internalsOffset

theorem digest_of {hash : Hash32} {commitment : Commitment} (same : hash.toBytes = commitment.bytes) :
    hash = commitment.digest := by
  rw [Commitment.digest, ← same, U256.toU256_toBytes]

theorem ModuleView.Shows.eq {view : ModuleView} {module : Module} (h : view.Shows module) :
    view = moduleView module := by
  obtain ⟨globals, size, maxPages, memory, tables, functions, extra, internals⟩ := view
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
  unfold moduleView
  rw [digest_of h1, h3, digest_of h4, digest_of h5, digest_of h6, h7, h8, ← h2, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

theorem moduleView_shows {module : Module} (size : module.memory.content.length < 2 ^ 64) :
    (moduleView module).Shows module where
  globals := Commitment.toBytes_digest (length_variablesRoot _)
  size := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt size)
  maxPages := rfl
  memory := Commitment.toBytes_digest (length_merkleNode (fun _ => Commitment.length_keccak _) _ _)
  tables := Commitment.toBytes_digest
    (length_merkleRoot (length_map_commitment fun _ => Commitment.length_keccak _))
  functions := Commitment.toBytes_digest
    (length_merkleRoot (length_map_commitment fun _ => Commitment.length_keccak _))
  extra := rfl
  internals := rfl

theorem length_le_of_wellFormed {memory : Memory} (h : memory.WellFormed) :
    memory.content.length ≤ 2 ^ 32 := by
  obtain ⟨⟨pages, whole⟩, few, most⟩ := h
  unfold Memory.pages at few
  rw [whole, Nat.mul_div_cancel_left _ (by decide)] at few
  rw [whole, show pageSize = 65536 from rfl]
  omega

theorem integerAt_eq {values : List Value} {depth : Nat} {x : BitVec 32}
    (h : values[depth]? = some (.i32 x)) : integerAt values depth = x.toNat := by
  unfold integerAt
  rw [h]

theorem trap_bind {α β : Type} (next : α → Run β) : (trap >>= next) = trap := rfl

theorem fail_bind {α β : Type} (next : α → Execution β) :
    (Execution.fail >>= next) = Execution.fail := rfl

/-! ## Taking the module -/

variable {mode : Mode} {origin : Running} {extra : Bytes} {count : Nat} {module : Module}

theorem Popped.modules {shown : Shown} {state : Running}
    (h : Popped mode origin extra count shown state) : state.modules = origin.modules := by
  rw [h.state]
  exact modules_withActive

theorem Popped.pc {shown : Shown} {state : Running}
    (h : Popped mode origin extra count shown state) : state.pc = origin.pc := by
  rw [h.state]
  exact pc_withActive

theorem Popped.module_eq {shown : Shown} {state : Running}
    (here : origin.modules[origin.pc.module.toNat]? = some module)
    (h : Popped mode origin extra count shown state) : shown.module = moduleView module := by
  obtain ⟨module', here', shows, -⟩ := h.stands.module
  rw [h.modules, h.pc, here] at here'
  cases here'
  exact shows.eq

/-- The programs take the module, which the rule has found already. -/
theorem follows_module_known {α β : Type} {before : Shown → Running → Prop}
    (here : origin.modules[origin.pc.module.toNat]? = some module)
    (start : ∀ shown state, before shown state → Popped mode origin extra count shown state)
    {next : ModuleView → Run α} {rule : Execution β} {good : α → β → Shown → Running → Prop}
    (rest : Follows mode before (next (moduleView module)) rule good) :
    Follows mode before (Check.module >>= next) rule good := by
  intro shown state h
  have run : (Check.module >>= next).run.run shown = (next (moduleView module)).run.run shown := by
    rw [← (start _ _ h).module_eq here]
    rfl
  rw [run]
  exact rest shown state h

/-- The rule takes the module. -/
theorem follows_module {α β : Type} {before : Shown → Running → Prop}
    (start : ∀ shown state, before shown state → Popped mode origin extra count shown state)
    {run : Run α} {next : Module → Execution β} {good : α → β → Shown → Running → Prop}
    (rest : ∀ module, origin.modules[origin.pc.module.toNat]? = some module →
      Follows mode before run (next module) good) :
    Follows mode before run (Execution.module >>= next) good := by
  intro shown state h result after ran
  obtain ⟨⟨middle, between⟩, one, two⟩ := Option.bind_eq_some_iff.mp ran
  have start := start _ _ h
  have one : (Execution.orInvalid state.modules[state.pc.module.toNat]?).run.run state =
    some (middle, between) := one
  rw [start.modules, start.pc] at one
  cases here : origin.modules[origin.pc.module.toNat]? with
  | none =>
    rw [here] at one
    cases one
  | some module =>
    rw [here] at one
    cases one
    exact rest module here shown state h result after two

/-! ## Changing the module -/

theorem moduleLeaf_length (state : Running) (index : Nat) : (moduleLeaf state index).bytes.length = 32 :=
  length_leafAt (length_map_commitment fun _ => Commitment.length_keccak _) index

/-- The module that runs is replaced, and the programs work out the root of the list again. -/
theorem follows_setModule {changed : ModuleView} {module' : Module} (shows : changed.Shows module') :
    Follows mode Stands (setModule changed) (Execution.setModule module') fun _ _ => Stands := by
  intro shown state h result after ran
  cases ran
  obtain ⟨module, here, -, path⟩ := h.module
  have small := (List.getElem?_eq_some_iff.mp here).1
  have others : ∀ position, position ≠ state.pc.module.toNat →
      moduleLeaf { state with modules := state.modules.set state.pc.module.toNat module' } position =
        moduleLeaf state position := fun position other => by
    unfold moduleLeaf
    dsimp only
    rw [List.map_set]
    exact leafAt_set position other
  obtain ⟨root, folded, same⟩ := fold_update (tag := "Module merkle tree:")
    (leaf := moduleLeaf state) (shown := changed.commitment) (lt_pow_clog small)
    (moduleLeaf_length state) others (by
      unfold moduleLeaf
      dsimp only
      rw [leafAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set_self small]
      exact shows.commitment)
  rw [← path, ← h.view.pc] at folded
  have run : (setModule changed).run.run shown = some (.ok (), { shown with
      module := changed
      view := { shown.view with modules := root.digest }
      proof := { shown.proof with folds := shown.proof.folds + shown.modulePath.length } }) := by
    change ((orRefuse (fold "Module merkle tree:" shown.view.pc.module.toNat changed.commitment
      shown.modulePath)) >>= fun root => _ : Run Unit).run.run shown = _
    rw [folded]
    rfl
  rw [run]
  intro _
  have whole : root.digest.toBytes =
      (modulesRoot (state.modules.set state.pc.module.toNat module')).bytes := by
    have eq : modulesRoot (state.modules.set state.pc.module.toNat module') =
        merkleNode "Module merkle tree:"
          (moduleLeaf { state with modules := state.modules.set state.pc.module.toNat module' })
          (Nat.clog 2 state.modules.length) 0 := by
      rw [modulesRoot, merkleRoot, List.length_map, List.length_set]
      rfl
    rw [Commitment.toBytes_digest (same ▸ length_merkleNode (moduleLeaf_length _) _ _), same, eq]
  refine ⟨{ h.view with
    otherValues := ⟨h.view.otherValues.inactive, h.view.otherValues.rest⟩
    otherFrames := ⟨h.view.otherFrames.inactive, h.view.otherFrames.rest⟩
    modules := whole }, module', List.getElem?_set_self small, shows, ?_⟩
  rw [path]
  dsimp only
  rw [List.length_set]
  exact (beside_congr others (by rw [Nat.pow_zero, Nat.div_one])).symm

/-! ## Global variables -/

variable {context : Context} {supply : Supply} {blobProof : Bytes} {state : Running}

theorem Standing.running {module : Module} (h : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) :
    module.commitment.Within mode.own := by
  have small := (List.getElem?_eq_some_iff.mp here).1
  have := merkleNode_within (height := 0) (count := Nat.clog 2 (state.modules.map Module.commitment).length)
    (index := 0) (by
      rw [Nat.zero_add]
      exact h.rest.right) state.pc.module.toNat (by
      rw [List.length_map]
      exact lt_pow_clog small)
  rw [Nat.mul_zero, Nat.zero_add] at this
  have eq : leafAt (state.modules.map Module.commitment) state.pc.module.toNat = module.commitment := by
    rw [leafAt, List.getD_eq_getElem?_getD, List.getElem?_map, here]
    rfl
  rwa [merkleNode, eq] at this

theorem Standing.memory_le {module : Module} (h : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) :
    module.memory.content.length ≤ 2 ^ 32 :=
  length_le_of_wellFormed (h.modules _ (List.mem_of_getElem? here)).memory

theorem Standing.memory_lt {module : Module} (h : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) :
    module.memory.content.length < 2 ^ 64 := Nat.lt_of_le_of_lt (h.memory_le here) (by decide)

/-- Read a global variable that is there. -/
theorem follows_global {α β : Type} {next : RawValue × List Hash32 → Run α} {rule : Execution β}
    {good : α → β → Shown → Running → Prop} (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) {place : Nat} {index : Index}
    (same : place = index.toNat) {value : Value} (there : module.globals[index.toNat]? = some value)
    (rest : Follows mode (Popped mode state [] count)
      (next (raw value, variablePath module.globals place)) rule good)
    (grows : ∀ a, Run.Grows (next a)) :
    Follows mode (Popped mode state (shownVariable module.globals index.toNat).bytes count)
      (read (.variable (moduleView module).globals place) >>= next) rule good := by
  subst same
  refine (follows_read (fact := fun _ => True) _ (fun proof honest => ?_)
    (rest.weaken (fun _ _ h => h.1) fun _ _ _ _ h => h) grows).weaken
    (fun _ _ h => ⟨h, trivial⟩) fun _ _ _ _ h => h
  refine yields_variable ((standing.running here).content.right.left.left.left.left.left.mono
      mode.own_le) (Commitment.toBytes_digest (length_variablesRoot _)) there
    (fun mine => ((standing.sizes mine).2 _ (List.mem_of_getElem? here)).globalCount) fun mine => ?_
  rw [honest mine, List.append_nil]

namespace Carried

theorem global_get (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) (index : Index) :
    Carried mode context supply blobProof state module (.global_get index) := by
  refine ⟨.global_get, rfl, follows_module_known here (fun _ _ h => h) ?_⟩
  refine follows_module (fun _ _ h => h) fun module' here' => ?_
  cases here.symm.trans here'
  refine .orInvalid fun value there => ?_
  exact follows_global standing here (index_digest index) there
    (follows_push_done Popped.stands_all rfl) fun _ => .push

theorem global_set (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) (index : Index) :
    Carried mode context supply blobProof state module (.global_set index) := by
  refine ⟨.global_set, rfl, (follows_pop (by decide)).bind (fun new new' => ?_) fun _ =>
    .bind .module fun _ => .bind (.read .variableAt) fun _ => .bind .orRefuse fun _ =>
      .bind (.read .folded) fun _ => .setModule⟩
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 1) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  refine follows_module_known here (fun _ _ h => h) ?_
  refine follows_module (fun _ _ h => h) fun module' here' => ?_
  cases here.symm.trans here'
  dsimp only
  split
  · exact .invalid
  rename_i small
  have small := Nat.lt_of_not_le small
  refine follows_global standing here (index_digest index) (List.getElem?_eq_getElem small) ?_
    fun _ => .bind .orRefuse fun _ => .bind (.read .folded) fun _ => .setModule
  obtain ⟨root, changed, same⟩ := variableRoot_eq small new'
  rw [← index_digest index] at changed
  refine .orRefuse (fun _ => ne_none changed) fun globals made => ?_
  cases changed.symm.trans made
  refine (follows_folded (fact := fun _ => True) ?_ fun _ => .setModule).weaken
    (fun _ _ h => ⟨h, trivial⟩) fun _ _ _ _ h => h
  have shows : ModuleView.Shows { moduleView module with globals := root }
      { module with globals := module.globals.set index.toNat new' } :=
    { moduleView_shows (standing.memory_lt here) with globals := same }
  exact (follows_setModule shows).weaken
    (fun _ _ h => h.1.stands) fun _ _ _ _ h => h.view

end Carried

end Blanc.Nitro.Check
