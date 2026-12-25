import Blanc.Nitro.Check.Memory
import Blanc.Nitro.Check.Modules
import Blanc.Nitro.Check.State

/-!
# Instructions about the global state
-/

namespace Blanc.Nitro.Check

open Jaune

variable {mode : Mode} {context : Context} {supply : Supply} {blobProof : Bytes} {state : Running}
  {module : Module}

/-- An instruction starts by reading the global state. -/
theorem follows_globalState {α β : Type} {next : GlobalState → Run α} {rule : Execution β}
    {good : α → β → Shown → Running → Prop} {left : Bytes} (standing : Standing mode state)
    (rest : Follows mode (Popped mode state left 0) (next state.globalState) rule good)
    (grows : ∀ a, Run.Grows (next a)) :
    Follows mode (Popped mode state (state.globalState.encoding.bytes ++ left) 0)
      (get >>= fun shown => read (.globalState shown.view.globalState) >>= next) rule good := by
  refine .named fun shown now start => .get (fun _ _ h => h.2.1) ?_
  have same : shown.view.globalState = state.globalState.commitment.digest := by
    have := start.stands.view.globalState
    rw [start.state, popped_zero standing.thread] at this
    rw [Commitment.digest, ← this, U256.toU256_toBytes]
  rw [same]
  refine (follows_read (fact := fun _ => True) (left := left) _ (fun proof honest =>
    yields_globalState (fun _ => standing.rest.left.left.left.mono mode.own_le)
      (Commitment.toBytes_digest (Commitment.length_keccak _)) honest)
    (rest.weaken (fun _ _ h => h.1) fun _ _ _ _ h => h) grows).weaken
    (fun _ _ h => ⟨h.1, trivial⟩) fun _ _ _ _ h => h

theorem View.Shows.withGlobalState {view : View} (h : view.Shows state)
    (globalState : GlobalState) :
    View.Shows { view with globalState := globalState.commitment.digest }
      { state with globalState } :=
  { h with
    globalState := Commitment.toBytes_digest (Commitment.length_keccak _)
    otherValues := ⟨h.otherValues.inactive, h.otherValues.rest⟩
    otherFrames := ⟨h.otherFrames.inactive, h.otherFrames.rest⟩ }

theorem Popped.globalState {origin : Running} {extra : Bytes} {count : Nat} {shown : Shown}
    (h : Popped mode origin extra count shown state) : state.globalState = origin.globalState := by
  rw [h.state]
  unfold popped withActive
  split <;> rfl

namespace Carried

theorem get_global_state_u64 (standing : Standing mode state) :
    Carried mode context supply blobProof state module .get_global_state_u64 := by
  refine ⟨.get_global_state_u64, rfl, ?_⟩
  rw [show (Instruction.shown state module supply blobProof .get_global_state_u64).bytes =
    state.globalState.encoding.bytes ++ [] from (List.append_nil _).symm]
  refine follows_globalState standing ?_ fun _ => by run_grows
  refine (follows_popInteger (by decide) .w32).bind (fun index index' => ?_) fun _ => by run_grows
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine .getRule (state := popped state 1) (fun _ _ h => h.2.2.state) ?_
  refine Follows.weaken (before := Popped mode state [] 1) ?_ (fun _ _ h => h.2.2)
    fun _ _ _ _ h => h
  have same : (popped state 1).globalState = state.globalState := by
    unfold popped withActive
    split <;> rfl
  dsimp only
  rw [same]
  generalize index.toNat = place
  match place with
  | 0 => exact follows_push_done Popped.stands_all rfl
  | 1 => exact follows_push_done Popped.stands_all rfl
  | place + 2 =>
    rw [ite_eq_left (Nat.le_add_left 2 place)]
    exact .fail fun _ _ h => h.stands.view

theorem set_global_state_u64 (standing : Standing mode state) :
    Carried mode context supply blobProof state module .set_global_state_u64 := by
  refine ⟨.set_global_state_u64, rfl, ?_⟩
  rw [show (Instruction.shown state module supply blobProof .set_global_state_u64).bytes =
    state.globalState.encoding.bytes ++ [] from (List.append_nil _).symm]
  refine follows_globalState standing ?_ fun _ => by
    unfold Operation.run.setGlobalState
    run_grows
  refine (follows_popInteger (by decide) .w64).bind (fun value value' => ?_) fun _ => by
    unfold Operation.run.setGlobalState
    run_grows
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine Follows.weaken (before := Popped mode state [] 1) ?_ (fun _ _ h => h.2.2)
    fun _ _ _ _ h => h
  refine (follows_popInteger (by decide) .w32).bind (fun index index' => ?_) fun _ => by
    unfold Operation.run.setGlobalState
    run_grows
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine .getRule (state := popped state 2) (fun _ _ h => h.2.2.state) ?_
  refine Follows.weaken (before := Popped mode state [] 2) ?_ (fun _ _ h => h.2.2)
    fun _ _ _ _ h => h
  have shows : ∀ globalState shown now, Popped mode state [] 2 shown now →
      View.Shows { shown.view with globalState := globalState.commitment.digest }
        { popped state 2 with globalState } := fun globalState shown now h => by
    have := h.stands.view.withGlobalState globalState
    rwa [h.state] at this
  have same : (popped state 2).globalState = state.globalState := by
    unfold popped withActive
    split <;> rfl
  dsimp only
  rw [same]
  generalize index.toNat = place
  match place with
  | 0 => exact .set (change := fun view => { view with globalState := _ }) (shows _)
  | 1 => exact .set (change := fun view => { view with globalState := _ }) (shows _)
  | place + 2 =>
    rw [ite_eq_left (Nat.le_add_left 2 place)]
    exact .fail fun _ _ h => h.stands.view

theorem get_global_state_bytes32 (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) :
    Carried mode context supply blobProof state module .get_global_state_bytes32 := by
  refine ⟨.get_global_state_bytes32, rfl, ?_⟩
  refine follows_globalState standing ?_ fun _ => by run_grows
  refine (follows_popInteger (by decide) .w32).bind (fun address address' => ?_) fun _ => by run_grows
  refine .assume (fact := address = address' ∧ state.active.values[0]? = some (.i32 address'))
    (fun _ _ h => ⟨h.1, h.2.1⟩) fun ⟨same, top⟩ => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 1) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  refine (follows_popInteger (by decide) .w32).bind (fun index index' => ?_) fun _ => by run_grows
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine .getRule (state := popped state 2) (fun _ _ h => h.2.2.state) ?_
  refine Follows.weaken (before := Popped mode state _ 2) ?_ (fun _ _ h => h.2.2)
    fun _ _ _ _ h => h
  have same : (popped state 2).globalState = state.globalState := by
    unfold popped withActive
    split <;> rfl
  dsimp only
  rw [same]
  -- What is left is the same for the two hashes.
  have write : ∀ value : Hash32, Follows mode (Popped mode state
      (module.memory.shownWord (integerAt state.active.values 0)).bytes 2)
      (readLeaf address.toNat >>= fun r => writeLeaf address.toNat value.toBytes r.2)
      (Execution.module >>= fun current =>
        Execution.orFail (current.memory.readWord address.toNat) >>= fun _ =>
        Execution.orFail (current.memory.write address.toNat value.toBytes) >>= fun memory =>
        Execution.setModule { current with memory }) Done := fun value => by
    refine follows_module (fun _ _ h => h) fun module' here' => ?_
    cases here.symm.trans here'
    refine follows_readLeaf (left := []) standing here (fun _ => ?_) (fun content word => ?_)
      fun _ => by run_grows
    · rw [integerAt_eq top, List.append_nil]
    · refine (follows_writeLeaf standing here word (U256.length_toBytes value).le ?_).weaken
        (fun _ _ h => h) fun _ _ _ _ h => h.view
      rw [U256.length_toBytes, List.drop_of_length_le (length_readWord word).le, List.append_nil]
  generalize index.toNat = place
  match place with
  | 0 => exact write _
  | 1 => exact write _
  | place + 2 =>
    rw [ite_eq_left (Nat.le_add_left 2 place)]
    exact .fail fun _ _ h => h.stands.view

theorem set_global_state_bytes32 (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) :
    Carried mode context supply blobProof state module .set_global_state_bytes32 := by
  refine ⟨.set_global_state_bytes32, rfl, ?_⟩
  unfold Operation.run Operation.run.setGlobalState
  refine follows_globalState standing ?_ fun _ => by run_grows
  refine (follows_popInteger (by decide) .w32).bind (fun address address' => ?_) fun _ => by run_grows
  refine .assume (fact := address = address' ∧ state.active.values[0]? = some (.i32 address'))
    (fun _ _ h => ⟨h.1, h.2.1⟩) fun ⟨same, top⟩ => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 1) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  refine (follows_popInteger (by decide) .w32).bind (fun index index' => ?_) fun _ => by run_grows
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 2) ?_ (fun _ _ h => h.2.2)
    fun _ _ _ _ h => h
  refine follows_module (fun _ _ h => h) fun module' here' => ?_
  cases here.symm.trans here'
  have shown : mode.honest → (module.memory.shownWord (integerAt state.active.values 0)).bytes =
      (module.memory.shownWord address.toNat).bytes ++ [] := fun _ => by
    rw [integerAt_eq top, List.append_nil]
  have shows : ∀ globalState shown now, Popped mode state [] 2 shown now →
      View.Shows { shown.view with globalState := globalState.commitment.digest }
        { popped state 2 with globalState } := fun globalState shown now h => by
    have := h.stands.view.withGlobalState globalState
    rwa [h.state] at this
  have same : (popped state 2).globalState = state.globalState := by
    unfold popped withActive
    split <;> rfl
  dsimp only
  generalize index.toNat = place
  match place with
  | 0 =>
    refine follows_readLeaf standing here shown (fun content word => ?_) fun _ => by run_grows
    refine .getRule (state := popped state 2) (fun _ _ h => h.state) ?_
    dsimp only
    rw [same]
    exact .set (change := fun view => { view with globalState := _ }) (shows _)
  | 1 =>
    refine follows_readLeaf standing here shown (fun content word => ?_) fun _ => by run_grows
    refine .getRule (state := popped state 2) (fun _ _ h => h.state) ?_
    dsimp only
    rw [same]
    exact .set (change := fun view => { view with globalState := _ }) (shows _)
  | place + 2 =>
    -- The rule reads memory first, but both fail.
    rw [ite_eq_left (Nat.le_add_left 2 place)]
    cases module.memory.readWord address.toNat with
    | none => exact .fail fun _ _ h => h.stands.view
    | some content =>
      exact .getRule (state := popped state 2) (fun _ _ h => h.state)
        (.fail fun _ _ h => h.stands.view)

end Carried

end Blanc.Nitro.Check
