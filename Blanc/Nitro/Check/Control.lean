import Blanc.Nitro.Check.Current

/-!
# Instructions about the stacks and the place in the program

`Pushed` is what is known after some values have been pushed and before the machine goes elsewhere.
-/

namespace Blanc.Nitro.Check

open Jaune

variable {mode : Mode} {context : Context} {supply : Supply} {blobProof : Bytes}
  {origin state : Running} {module : Module} {extra : Bytes} {count : Nat}

/-- What is shown stands for a machine that differs from `origin` only in the values. -/
structure Pushed (mode : Mode) (origin : Running) (shown : Shown) (state : Running) : Prop where
  stands : Stands shown state
  frames : state.active.frames = origin.active.frames
  /-- An honest proof shows a frame, if there is one. -/
  frame : mode.honest → shown.view.frames.top = none → origin.active.frames = []
  modules : state.modules = origin.modules
  pc : state.pc = origin.pc

theorem Popped.pushed {shown : Shown} {state : Running}
    (h : Popped mode origin extra count shown state) : Pushed mode origin shown state :=
  ⟨h.stands, frames_popped h, h.frame, h.modules, h.pc⟩

theorem Pushed.module_eq {shown : Shown} {state : Running}
    (here : origin.modules[origin.pc.module.toNat]? = some module)
    (h : Pushed mode origin shown state) : shown.module = moduleView module := by
  obtain ⟨module', here', shows, -⟩ := h.stands.module
  rw [h.modules, h.pc, here] at here'
  cases here'
  exact shows.eq

theorem Pushed.modules_eq {shown : Shown} {state : Running} (h : Pushed mode origin shown state) :
    shown.view.modules = (modulesRoot origin.modules).digest :=
  digest_of (h.modules ▸ h.stands.view.modules)

theorem follows_push_more {a : RawValue} {b : Value} (same : a = raw b) :
    Follows mode (Pushed mode origin) (push a) (Execution.push b) fun _ _ => Pushed mode origin := by
  intro shown state h result after ran
  have ran : (Execution.setThread { state.active with values := b :: state.active.values }).run.run
      state = some (result, after) := ran
  rw [setThread_run] at ran
  cases ran
  intro _
  obtain ⟨top, below, whole, shows, rest⟩ := h.stands.view.values
  refine ⟨h.stands.withActive ⟨b :: top, below, congrArg (b :: ·) whole,
    by dsimp only; rw [same, shows]; rfl, rest⟩ h.stands.view.frames, ?_, h.frame, ?_, ?_⟩
  · exact (congrArg Thread.frames active_withActive).trans h.frames
  · exact modules_withActive.trans h.modules
  · exact pc_withActive.trans h.pc

/-- Both take the place in the program. -/
theorem follows_pc {α β : Type} {next : Shown → Run α} {next' : Running → Execution β}
    {before : Shown → Running → Prop} {good : α → β → Shown → Running → Prop}
    (start : ∀ shown state, before shown state → Pushed mode origin shown state)
    (rest : ∀ shown state, shown.view.pc = origin.pc → state.pc = origin.pc →
      shown.view.modules = (modulesRoot origin.modules).digest → state.modules = origin.modules →
      shown.module = moduleView module → Follows mode before (next shown) (next' state) good)
    (here : origin.modules[origin.pc.module.toNat]? = some module) :
    Follows mode before (get >>= next) (get >>= next') good := by
  intro shown state h
  have := start _ _ h
  exact rest shown state (this.stands.view.pc.trans this.pc) this.pc this.modules_eq this.modules
    (this.module_eq here) shown state h

/-- Both go on elsewhere. -/
theorem follows_goTo {before : Shown → Running → Prop} {pc : ProgramCounter}
    (start : ∀ shown state, before shown state → shown.view.Shows state) :
    Follows mode before (goTo pc) (Execution.goTo pc) Done := by
  intro shown state h result after ran
  cases ran
  intro _
  exact
    { start _ _ h with
      pc := rfl
      otherValues := ⟨(start _ _ h).otherValues.inactive, (start _ _ h).otherValues.rest⟩
      otherFrames := ⟨(start _ _ h).otherFrames.inactive, (start _ _ h).otherFrames.rest⟩ }

theorem follows_pushCall {a b : Index} (here : origin.modules[origin.pc.module.toNat]? = some module) :
    Follows mode (Pushed mode origin) (pushCall a b) (Execution.pushCall a b)
      fun _ _ => Pushed mode origin := by
  unfold pushCall Execution.pushCall
  refine follows_pc (fun _ _ h => h) (fun shown state pc pc' _ _ _ => ?_) here
  rw [pc, pc']
  exact (follows_push_more rfl).bind (fun _ _ => (follows_push_more rfl).bind
    (fun _ _ => follows_push_more rfl) fun _ => .push) fun _ => .bind .push fun _ => .push

/-- The innermost frame after some pushes. -/
theorem follows_frame_pushed {α β : Type} {next : RawFrame → Run α} {next' : Frame → Execution β}
    {good : α → β → Shown → Running → Prop}
    (rest : ∀ a innermost, a.Shows innermost →
      Follows mode (Pushed mode origin) (next a) (next' innermost) good) :
    Follows mode (Pushed mode origin) (frame >>= next) (Execution.frame >>= next') good := by
  intro shown state h result after ran
  have run : (frame >>= next).run.run shown =
      (Check.orRefuse shown.view.frames.top >>= next).run.run shown := rfl
  have ran : (Execution.orInvalid state.active.frames.head? >>= next').run.run state =
    some (result, after) := ran
  rw [run]
  have frames := h.stands.view.frames
  rw [h.frames] at ran frames
  unfold Frames.Shows at frames
  cases top : shown.view.frames.top with
  | none =>
    rw [top] at frames
    cases eq : origin.active.frames with
    | nil =>
      rw [eq] at ran
      cases ran
    | cons _ _ =>
      intro honest
      have := h.frame honest top
      rw [eq] at this
      cases this
  | some a =>
    rw [top] at frames
    obtain ⟨innermost, outer, eq, shows, -⟩ := frames
    rw [eq] at ran
    exact rest a innermost shows shown state h result after ran

theorem follows_callForCaller {before : Shown → Running → Prop} {number function : Index}
    (here : origin.modules[origin.pc.module.toNat]? = some module)
    (start : ∀ shown state, before shown state → Pushed mode origin shown state) :
    Follows mode before (callForCaller number function) (Execution.callForCaller number function)
      Done := by
  refine Follows.weaken (before := Pushed mode origin) ?_ start fun _ _ _ _ h => h
  refine follows_frame_pushed fun a innermost shows => ?_
  rw [shows.callerModule, shows.callerInternals]
  exact (follows_pushCall here).bind (fun _ _ => follows_goTo fun _ _ h => h.stands.view)
    fun _ => .goTo

theorem near_index {argument : Hash32} {index : Index} (same : argument.toNat = index.toNat) :
    near argument = pure index := by
  unfold near Check.require
  rw [same, ite_eq_left index.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem follows_addIndex {α β : Type} {a b : Index} {next : Index → Run α}
    {next' : Index → Execution β} {before : Shown → Running → Prop}
    {good : α → β → Shown → Running → Prop} (rest : Follows mode before (next (a + b)) (next' (a + b)) good) :
    Follows mode before (addIndex a b >>= next) (Execution.addIndex a b >>= next') good := by
  unfold addIndex Execution.addIndex Check.require
  split
  · exact rest
  · exact .invalid

/-- The argument that names a module and a function in it. -/
theorem pair_digest (number function : Index) :
    (Nitro.number 32 (number.toNat * 2 ^ 32 + function.toNat)).digest.toNat =
      number.toNat * 2 ^ 32 + function.toNat := by
  have := number.isLt
  have := function.isLt
  exact number_digest (by omega)

theorem pair_module (number function : Index) :
    BitVec.ofNat 32 ((number.toNat * 2 ^ 32 + function.toNat) / 2 ^ 32) = number := by
  have := number.isLt
  have := function.isLt
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_ofNat]
  omega

theorem pair_function (number function : Index) :
    BitVec.ofNat 32 (number.toNat * 2 ^ 32 + function.toNat) = function := by
  have := number.isLt
  have := function.isLt
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_ofNat]
  omega

theorem low_index {argument : Hash32} {index : Index} (same : argument.toNat = index.toNat) :
    low argument = index := by
  unfold low
  rw [same, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The internal stack changes, and nothing else. -/
theorem View.Shows.withInternal {view : View} {state : Running} (h : view.Shows state)
    {internal : Window} {internalStack : List Value} (shows : internal.Shows internalStack) :
    View.Shows { view with internal } { state with internalStack } :=
  { h with
    internal := shows
    otherValues := ⟨h.otherValues.inactive, h.otherValues.rest⟩
    otherFrames := ⟨h.otherFrames.inactive, h.otherFrames.rest⟩ }

namespace Carried

variable (here : state.modules[state.pc.module.toNat]? = some module)

include here in
theorem call (function : Index) :
    Carried mode context supply blobProof state module (.call function) := by
  refine ⟨.call, rfl, ?_⟩
  refine follows_pc (fun _ _ h => h.pushed) (fun shown now pc pc' _ _ _ => ?_) here
  rw [pc, pc', near_index (argument := (Instruction.call function).argument.digest)
    (index_digest function), pure_bind]
  exact follows_callForCaller here fun _ _ h => h.pushed

theorem return_ : Carried mode context supply blobProof state module .return := by
  refine ⟨.return, rfl, ?_⟩
  refine follows_thread ?_
  dsimp only
  split
  · exact .invalid
  rename_i innermost outer eq
  refine follows_frame_known eq fun frame shows => ?_
  refine Follows.bind (follows_setFrames (origin := state) (count := 0)
    (thread := { state.active with values := state.active.values.drop 0, frames := outer })
    (change := fun frames => { frames with top := none }) (fun shown now h => ⟨h.1, ?_⟩) rfl)
    (fun _ _ => ?_) fun _ => .goToValue
  · have frames := h.1.stands.view.frames
    rw [frames_popped h.1, eq] at frames
    unfold Frames.Shows at frames
    rw [h.2] at frames
    obtain ⟨_, _, both, -, below⟩ := frames
    cases both
    exact below
  · unfold goToValue
    rw [shows.returnTo]
    cases innermost.returnTo with
    | internalRef pc =>
      have number : (raw (.internalRef pc)).content.toNat = pc.number := raw_content _
      rw [number, ite_eq_left ⟨rfl, pc_number_lt pc⟩, place_number]
      exact follows_goTo fun _ _ h => h.view
    | refNull =>
      rw [ite_eq_right fun h => absurd (show (4 : UInt8) = 6 from h.1) (by decide)]
      exact .fail fun _ _ h => h.view
    | _ => exact .invalid

include here in
theorem cross_module_call (number function : Index) :
    Carried mode context supply blobProof state module (.cross_module_call number function) := by
  refine ⟨.cross_module_call, rfl, ?_⟩
  refine follows_pc (fun _ _ h => h.pushed) (fun shown now pc pc' _ _ _ => ?_) here
  refine follows_module_known here (fun _ _ h => h) ?_
  refine follows_module (fun _ _ h => h) fun module' here' => ?_
  cases here.symm.trans here'
  rw [pc, pc']
  refine Follows.weaken (before := Pushed mode state) ?_ (fun _ _ h => h.pushed) fun _ _ _ _ h => h
  refine (follows_pushCall here).bind (fun _ _ => ?_) fun _ => by run_grows
  have := number.isLt
  have := function.isLt
  unfold Instruction.argument low
  dsimp only
  rw [pair_digest, pair_module, pair_function]
  exact .require (fun _ => by omega) fun _ => follows_goTo fun _ _ h => h.stands.view

include here in
theorem cross_module_forward (number function : Index) :
    Carried mode context supply blobProof state module (.cross_module_forward number function) := by
  refine ⟨.cross_module_forward, rfl, ?_⟩
  have := number.isLt
  have := function.isLt
  unfold Operation.run Instruction.argument low
  dsimp only
  rw [pair_digest, pair_module, pair_function]
  exact .require (fun _ => by omega) fun _ => follows_callForCaller here fun _ _ h => h.pushed

include here in
theorem caller_module_internal_call (index : Index) :
    Carried mode context supply blobProof state module (.caller_module_internal_call index) := by
  refine ⟨.caller_module_internal_call, rfl, ?_⟩
  refine follows_pc (fun _ _ h => h.pushed) (fun shown now pc pc' _ _ _ => ?_) here
  refine follows_module_known here (fun _ _ h => h) ?_
  refine follows_module (fun _ _ h => h) fun module' here' => ?_
  cases here.symm.trans here'
  rw [pc, pc']
  refine Follows.weaken (before := Pushed mode state) ?_ (fun _ _ h => h.pushed) fun _ _ _ _ h => h
  refine (follows_pushCall here).bind (fun _ _ => ?_) fun _ => by run_grows
  refine follows_frame_pushed fun frame innermost shows => ?_
  rw [shows.callerModule, shows.callerInternals]
  dsimp only
  split
  · exact .fail fun _ _ h => h.stands.view
  · rw [near_index
      (argument := (Instruction.caller_module_internal_call index).argument.digest)
      (index_digest index), pure_bind]
    exact follows_addIndex (follows_goTo fun _ _ h => h.stands.view)

theorem cross_module_internal_call (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) (index : Index) :
    Carried mode context supply blobProof state module (.cross_module_internal_call index) := by
  refine ⟨.cross_module_internal_call, rfl,
    (follows_popInteger (by decide) .w32).bind (fun called called' => ?_) fun _ => by run_grows⟩
  refine .assume (fact := called = called' ∧ state.active.values[0]? = some (.i32 called'))
    (fun _ _ h => ⟨h.1, h.2.1⟩) fun ⟨same, top⟩ => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 1) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  refine follows_pc (fun _ _ h => h.pushed) (fun shown now _ _ root modules _ => ?_) here
  rw [root, modules]
  refine .orInvalid fun target there => ?_
  refine (follows_read (fact := fun _ => True) (left := []) (moduleView target)
    (fun proof honest => ?_) ?_ fun _ => ?_).weaken (fun _ _ h => ⟨h, trivial⟩) fun _ _ _ _ h => h
  · have size := (length_le_of_wellFormed
      (standing.modules _ (List.mem_of_getElem? there)).memory).trans_lt
        (by decide : 2 ^ 32 < 2 ^ 64)
    have gives := gives_module (mode := mode) (left := []) (proof := proof)
      (standing.rest.right.mono mode.own_le)
      (Commitment.toBytes_digest (length_modulesRoot state.modules)) there size
      (fun mine => (standing.sizes mine).1) fun mine => by
        rw [honest mine, List.append_nil]
        unfold Instruction.shown
        dsimp only
        rw [integerAt_eq top]
        rw [show state.modules[called.toNat]? = some target from there]
    have run : (do
        let target ← Reading.module
        let _ ← openLeaf "Module merkle tree:" called.toNat target.commitment
          (modulesRoot state.modules).digest
        return target : Reading ModuleView) proof = ((do
        let module ← Reading.module
        let path ← openLeaf "Module merkle tree:" called.toNat module.commitment
          (modulesRoot state.modules).digest
        return (module, path) : Reading _) proof).map fun r => (r.1.1, r.2) := by
      change Option.bind _ _ = Option.map _ (Option.bind _ _)
      cases Reading.module proof with
      | none => rfl
      | some r =>
        obtain ⟨view, proof'⟩ := r
        change Option.bind (openLeaf "Module merkle tree:" called.toNat view.commitment
          (modulesRoot state.modules).digest proof') _ =
          Option.map _ (Option.bind (openLeaf "Module merkle tree:" called.toNat view.commitment
            (modulesRoot state.modules).digest proof') _)
        cases openLeaf "Module merkle tree:" called.toNat view.commitment
          (modulesRoot state.modules).digest proof' <;> rfl
    rw [run]
    revert gives
    generalize ((do
        let module ← Reading.module
        let path ← openLeaf "Module merkle tree:" called.toNat module.commitment
          (modulesRoot state.modules).digest
        return (module, path) : Reading _) proof) = ran
    intro gives
    cases ran with
    | none => exact gives
    | some r => exact fun fair => ⟨(gives fair).1.eq, (gives fair).2.2⟩
  · refine follows_pc (fun _ _ h => h.1.pushed) (fun shown now pc pc' _ _ _ => ?_) here
    refine follows_module_known here (fun _ _ h => h.1) ?_
    refine follows_module (fun _ _ h => h.1) fun module' here' => ?_
    cases here.symm.trans here'
    rw [pc, pc']
    refine Follows.weaken (before := Pushed mode state) ?_ (fun _ _ h => h.1.pushed)
      fun _ _ _ _ h => h
    refine (follows_pushCall here).bind (fun _ _ => ?_) fun _ => by run_grows
    rw [low_index
      (argument := (Instruction.cross_module_internal_call index).argument.digest)
      (index_digest index)]
    exact follows_addIndex (follows_goTo fun _ _ h => h.stands.view)
  · run_grows

include here in
theorem jump (target : Index) : Carried mode context supply blobProof state module (.jump target) := by
  refine ⟨.jump, rfl, ?_⟩
  unfold Operation.run
  dsimp only
  rw [near_index (argument := (Instruction.jump target).argument.digest) (index_digest target),
    pure_bind]
  refine follows_pc (fun _ _ h => h.pushed) (fun shown now pc pc' _ _ _ => ?_) here
  rw [pc, pc']
  exact follows_goTo fun _ _ h => h.stands.view

include here in
theorem jump_if (target : Index) :
    Carried mode context supply blobProof state module (.jump_if target) := by
  refine ⟨.jump_if, rfl,
    (follows_popInteger (by decide) .w32).bind (fun condition condition' => ?_) fun _ => by run_grows⟩
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 1) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  dsimp only
  split
  · rw [near_index (argument := (Instruction.jump_if target).argument.digest)
      (index_digest target), pure_bind]
    refine follows_pc (fun _ _ h => h.pushed) (fun shown now pc pc' _ _ _ => ?_) here
    rw [pc, pc']
    exact follows_goTo fun _ _ h => h.stands.view
  · exact .pure fun _ _ h => h.stands.view

theorem halt_and_set_finished :
    Carried mode context supply blobProof state module .halt_and_set_finished := by
  refine ⟨.halt_and_set_finished, rfl, ?_⟩
  rintro shown state h _ _ ⟨⟩
  exact fun _ => ⟨rfl, h.stands.view⟩

/-! ## Stacks -/

theorem dup : Carried mode context supply blobProof state module .dup := by
  refine ⟨.dup, rfl, (follows_pop (by decide)).bind (fun value value' => ?_) fun _ => by run_grows⟩
  refine .assume (fun _ _ h => h.1) fun same => ?_
  exact (follows_push (fun _ _ h => h.2.2.stands) same).bind
    (fun _ _ => follows_push_done (fun _ _ h => h) same) fun _ => .push

theorem init_frame (types : List ValueType) :
    Carried mode context supply blobProof state module (.init_frame types) := by
  refine ⟨.init_frame, rfl,
    (follows_popInteger (by decide) .w32).bind (fun internals internals' => ?_) fun _ => by run_grows⟩
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 1) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  refine (follows_popInteger (by decide) .w32).bind (fun caller caller' => ?_) fun _ => by run_grows
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 2) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  refine (follows_pop (by decide)).bind (fun place place' => ?_) fun _ => .modifyView
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 3) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  refine follows_thread ?_
  refine (follows_setFrames (change := fun frames => ⟨some
      { returnTo := raw place', locals := _, callerModule := caller, callerInternals := internals },
      frames.commitment.digest⟩) (fun shown now h => ⟨h, ?_⟩) rfl).weaken (fun _ _ h => h)
    fun _ _ _ _ h => h.view
  have frames := h.stands.view.frames
  rw [frames_popped h] at frames
  exact ⟨_, _, rfl,
    { returnTo := rfl
      locals := Commitment.toBytes_digest (length_variablesRoot _)
      callerModule := rfl
      callerInternals := rfl },
    (Commitment.toBytes_digest (Frames.length_commitment _)).trans frames.commitment⟩

theorem move_to_internal :
    Carried mode context supply blobProof state module .move_to_internal := by
  refine ⟨.move_to_internal, rfl,
    (follows_pop (by decide)).bind (fun value value' => ?_) fun _ => .modifyView⟩
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  rintro shown now ⟨-, -, h⟩ _ _ ⟨⟩
  intro _
  obtain ⟨top, below, whole, shows, rest⟩ := h.stands.view.internal
  exact h.stands.view.withInternal ⟨value' :: top, below, congrArg (value' :: ·) whole,
    congrArg (raw value' :: ·) shows, rest⟩

theorem move_from_internal :
    Carried mode context supply blobProof state module .move_from_internal := by
  refine ⟨.move_from_internal, rfl, ?_⟩
  intro shown now h result after ran
  have ran : (match now.internalStack with
      | [] => Execution.invalid
      | top :: below => do
        set { now with internalStack := below }
        Execution.push top : Execution Unit).run.run now = some (result, after) := ran
  have run : (Operation.run context (Instruction.argument .move_from_internal).digest
      .move_from_internal).run.run shown = (match shown.view.internal.shown with
      | [] => Check.refuse
      | top :: rest => do
        modifyView fun view => { view with internal := { view.internal with shown := rest } }
        push top : Run Unit).run.run shown := rfl
  rw [run]
  have internal : now.internalStack = state.internalStack := by
    rw [h.state]
    exact internal_withActive
  obtain ⟨top, below, whole, shows, rest⟩ := h.stands.view.internal
  rw [shows]
  cases top with
  | nil =>
    intro honest
    have enough := h.internal honest
    rw [shows, ← internal] at enough
    cases eq : now.internalStack with
    | nil =>
      rw [eq] at ran
      cases ran
    | cons a l =>
      rw [eq, List.length_cons, List.map_nil, List.length_nil] at enough
      omega
  | cons value top =>
    rw [whole] at ran
    have view := h.stands.view.withInternal (internal := { shown.view.internal with
      shown := top.map raw }) (internalStack := top ++ below) ⟨top, below, rfl, rfl, rest⟩
    have stands : Stands { shown with view := { shown.view with internal :=
        { shown.view.internal with shown := top.map raw } } }
        { now with internalStack := top ++ below } := ⟨view, h.stands.module⟩
    exact follows_push_done (mode := mode) (before := Stands) (fun _ _ h => h) (rfl : raw value = _)
      _ _ stands result after ran

end Carried

end Blanc.Nitro.Check
