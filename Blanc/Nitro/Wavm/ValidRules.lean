import Blanc.Nitro.Wavm.Valid
import Mathlib.Data.List.Forall2

/-!
# Rules for the actions of a typed machine

`Does` says that an action gives a result, and what holds then. Each action of `Execution` has one
rule here. The rules speak of a state through `At`, which names its modules, place and stacks.
-/

namespace Blanc.Nitro

open Jaune

theorem forall₂_lookup {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {i : Nat} {a : α} (at_i : l[i]? = some a) :
    ∃ b, l'[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => cases at_i
  | cons r _ ih =>
    cases i with
    | zero =>
      cases at_i
      exact ⟨_, rfl, r⟩
    | succ i => exact ih at_i

theorem HaveTypes.lookup {values : List Value} {types : List ValueType}
    (h : HaveTypes values types) {i : Nat} {type : ValueType} (at_i : types[i]? = some type) :
    ∃ value, values[i]? = some value ∧ value.HasType type :=
  forall₂_lookup (R := fun type value => Value.HasType value type) h.flip at_i

theorem HaveTypes.set {values : List Value} {types : List ValueType} (h : HaveTypes values types)
    {i : Nat} {value : Value} {type : ValueType} (at_i : types[i]? = some type)
    (typed : value.HasType type) : HaveTypes (values.set i value) types := by
  induction h generalizing i with
  | nil => cases at_i
  | cons r rest ih =>
    cases i with
    | zero =>
      cases at_i
      exact .cons typed rest
    | succ i => exact .cons r (ih at_i)

theorem HaveTypes.one {values : List Value} {a : ValueType} (h : HaveTypes values [a]) :
    ∃ x, values = [x] ∧ x.HasType a := by
  rcases h with _ | ⟨hx, ⟨⟩⟩
  exact ⟨_, rfl, hx⟩

theorem HaveTypes.two {values : List Value} {a b : ValueType} (h : HaveTypes values [a, b]) :
    ∃ x y, values = [x, y] ∧ x.HasType a ∧ y.HasType b := by
  rcases h with _ | ⟨hx, _ | ⟨hy, ⟨⟩⟩⟩
  exact ⟨_, _, rfl, hx, hy⟩

theorem HaveTypes.append_inv {values : List Value} {first second : List ValueType}
    (h : HaveTypes values (first ++ second)) :
    ∃ a b, values = a ++ b ∧ HaveTypes a first ∧ HaveTypes b second :=
  ⟨_, _, (List.take_append_drop first.length values).symm, List.forall₂_take_append _ _ _ h,
    List.forall₂_drop_append _ _ _ h⟩

theorem StartWith.lookup {values : List Value} {types : List ValueType}
    (h : StartWith values types) {i : Nat} {type : ValueType} (at_i : types[i]? = some type) :
    ∃ value, values[i]? = some value ∧ value.HasType type := by
  obtain ⟨value, at_value, typed⟩ := HaveTypes.lookup h at_i
  rw [List.getElem?_take] at at_value
  split at at_value
  · exact ⟨value, at_value, typed⟩
  · cases at_value

theorem StartWith.set {values : List Value} {types : List ValueType} (h : StartWith values types)
    {i : Nat} {value : Value} {type : ValueType} (at_i : types[i]? = some type)
    (typed : value.HasType type) : StartWith (values.set i value) types := by
  unfold StartWith
  rw [List.take_set]
  exact HaveTypes.set h at_i typed

theorem startWith_nil {values : List Value} : StartWith values [] := .nil

theorem Value.HasType.i32 {value : Value} (h : value.HasType .i32) : ∃ x, value = .i32 x := by
  rcases h with h | ⟨-, h | h⟩ <;> cases value <;> cases h
  exact ⟨_, rfl⟩

theorem Value.HasType.i64 {value : Value} (h : value.HasType .i64) : ∃ x, value = .i64 x := by
  rcases h with h | ⟨-, h | h⟩ <;> cases value <;> cases h
  exact ⟨_, rfl⟩

theorem Value.HasType.f32 {value : Value} (h : value.HasType .f32) : ∃ x, value = .f32 x := by
  rcases h with h | ⟨-, h | h⟩ <;> cases value <;> cases h
  exact ⟨_, rfl⟩

theorem Value.HasType.f64 {value : Value} (h : value.HasType .f64) : ∃ x, value = .f64 x := by
  rcases h with h | ⟨-, h | h⟩ <;> cases value <;> cases h
  exact ⟨_, rfl⟩

theorem startWith_initial {types : List ValueType} :
    StartWith (types.map ValueType.initial) types := by
  unfold StartWith
  rw [List.take_of_length_le (List.length_map _).le]
  exact List.forall₂_map_left_iff.mpr <| List.forall₂_same.mpr fun type _ => by
    cases type <;> first
      | exact .inl rfl
      | exact .inr ⟨rfl, .inl rfl⟩
      | exact .inr ⟨rfl, .inr rfl⟩

variable {certificate : Certificate}

/--
The values of the running function can be replaced, and the place moved inside the function.
-/
theorem Certificate.Holds.split {pc : ProgramCounter} {types : List ValueType}
    {locals : Option (List ValueType)} {frames : List Frame} {values : List Value}
    (h : certificate.Holds pc types locals frames values) :
    ∃ own below, values = own ++ below ∧ HaveTypes own types ∧
      ∀ pc' types' own', certificate.function pc' = certificate.function pc →
        HaveTypes own' types' → certificate.Holds pc' types' locals frames (own' ++ below) := by
  cases h with
  | bare typed =>
    refine ⟨_, [], (List.append_nil _).symm, typed, fun _ _ own' _ typed' => ?_⟩
    rw [List.append_nil]
    exact .bare typed'
  | outermost function locals caller returnTo typed =>
    refine ⟨_, [], (List.append_nil _).symm, typed, fun _ _ own' same typed' => ?_⟩
    rw [List.append_nil]
    exact .outermost (same.trans function) locals caller returnTo typed'
  | called function locals caller returnTo typed place outer =>
    exact ⟨_, _, rfl, typed, fun _ _ _ same typed' =>
      .called (same.trans function) locals caller returnTo typed' place outer⟩

/--
A thread whose function has local variables has a frame, and its variables can be replaced.
-/
theorem Certificate.Holds.frame {pc : ProgramCounter} {types locals : List ValueType}
    {frames : List Frame} {values : List Value} {function : FunctionCertificate}
    (h : certificate.Holds pc types (some locals) frames values)
    (function_eq : certificate.function pc = some function) :
    ∃ frame outer, frames = frame :: outer ∧ StartWith frame.locals locals ∧
      function.CallerFits certificate frame ∧ ∀ vars locals', StartWith vars locals' →
        certificate.Holds pc types (some locals') ({ frame with locals := vars } :: outer)
          values := by
  cases h with
  | outermost same locals caller returnTo typed =>
    cases function_eq.symm.trans same
    exact ⟨_, _, rfl, locals, caller, fun _ _ h => .outermost same h caller returnTo typed⟩
  | called same locals caller returnTo typed place outer =>
    cases function_eq.symm.trans same
    exact ⟨_, _, rfl, locals, caller, fun _ _ h => .called same h caller returnTo typed place outer⟩

theorem Certificate.ThreadTyped.anyInternal {pc : ProgramCounter} {thread : Thread}
    (h : certificate.ThreadTyped pc [] thread) (internal : List Value) :
    certificate.ThreadTyped pc internal thread := by
  cases h with
  | entering function first holds => exact .entering function first holds
  | @inside type _ found stack holds =>
    refine .inside found ?_ holds
    unfold StartWith at stack
    rw [List.take_nil] at stack
    rw [List.forall₂_nil_left_iff.mp stack]
    exact startWith_nil

/--
Values can be put on top of what the running function has.
-/
theorem Certificate.Holds.under {pc : ProgramCounter} {types rest : List ValueType}
    {locals : Option (List ValueType)} {frames : List Frame} {values below : List Value}
    (h : certificate.Holds pc rest locals frames below) (typed : HaveTypes values types) :
    certificate.Holds pc (types ++ rest) locals frames (values ++ below) := by
  obtain ⟨own, lower, rfl, own_typed, rebuild⟩ := h.split
  rw [← List.append_assoc]
  exact rebuild _ _ _ rfl (List.rel_append typed own_typed)

namespace Execution

/--
What a machine in the middle of a step is known to be: its modules, its place, the running thread
and the internal stack. If it fails, it leaves a typed machine.
-/
structure At (certificate : Certificate) (state : Running) (modules : List Module)
    (pc : ProgramCounter) (thread : Thread) (internal : List Value) : Prop where
  program : certificate.Valid modules
  modules_eq : state.modules = modules
  pc_eq : state.pc = pc
  thread_eq : state.active = thread
  internal_eq : state.internalStack = internal
  recovery : ∀ place ∈ state.recovery,
    state.cothreads ≠ [] ∧ certificate.ThreadTyped place [] state.main

/--
From `state`, the action gives something with the property `post`, or it ends the program, or it
fails and leaves a machine that agrees with the certificate `failing`.
-/
def Does {α : Type} (failing : Certificate) (action : Execution α) (state : Running) (post : α → Running → Prop) :
    Prop :=
  ∃ result after, action.run state = some (result, after) ∧
    match result with
    | .ok x => post x after
    | .error .finish => True
    | .error .failure => after.afterFailure.Typed failing

variable {failing : Certificate} {α β : Type} {post : α → Running → Prop} {state : Running} {modules : List Module}
  {pc : ProgramCounter} {thread : Thread} {internal : List Value}

theorem does_pure {x : α} (h : post x state) : Does failing (pure x) state post := ⟨_, _, rfl, h⟩

theorem does_bind {action : Execution α} {next : α → Execution β} {post : β → Running → Prop}
    (h : Does failing action state fun x after => Does failing (next x) after post) :
    Does failing (action >>= next) state post := by
  obtain ⟨result, middle, ran, holds⟩ := h
  have run : (action >>= next).run state = (action.run state >>= fun p => match p with
      | (.ok x, after) => (next x).run after
      | (.error e, after) => some (.error e, after)) := by
    change (action.run state >>= fun p => _) = _
    congr 1
    funext ⟨r, s⟩
    cases r <;> rfl
  rw [ran] at run
  rcases result with e | x
  · cases e <;> exact ⟨_, _, run, holds⟩
  · obtain ⟨result, after, ran, holds⟩ := holds
    exact ⟨result, after, run.trans ran, holds⟩

theorem Does.mono {action : Execution α} {weaker : α → Running → Prop}
    (h : Does failing action state post) (le : ∀ x after, post x after → weaker x after) :
    Does failing action state weaker := by
  obtain ⟨result, after, ran, holds⟩ := h
  refine ⟨result, after, ran, ?_⟩
  rcases result with (_ | _) | x
  · exact holds
  · exact holds
  · exact le x after holds

theorem does_finish : Does failing (throw .finish) state post := ⟨_, _, rfl, trivial⟩

theorem does_get {post : Running → Running → Prop} (h : post state state) :
    Does failing get state post := ⟨_, _, rfl, h⟩

theorem does_set {after : Running} {post : Unit → Running → Prop} (h : post () after) :
    Does failing (set after) state post := ⟨_, _, rfl, h⟩

theorem does_orInvalid {x : Option α} {y : α} (found : x = some y) (h : post y state) :
    Does failing (orInvalid x) state post := by
  subst found
  exact does_pure h

theorem does_addIndex {a b : Index} {post : Index → Running → Prop}
    (fits : a.toNat + b.toNat < 2 ^ 32) (h : post (a + b) state) :
    Does failing (addIndex a b) state post := by
  unfold addIndex
  rw [ite_eq_left fits]
  exact does_pure h

namespace At

variable (at_state : At certificate state modules pc thread internal)
include at_state

theorem fail : Does certificate fail state post := by
  refine ⟨_, _, rfl, ?_⟩
  dsimp only
  unfold Running.afterFailure
  split
  · trivial
  · rename_i place eq
    obtain ⟨-, main⟩ := at_state.recovery place eq
    exact ⟨at_state.modules_eq ▸ at_state.program, main.anyInternal _,
      fun _ h => by cases h⟩

theorem orFail {x : Option α} (h : ∀ y, x = some y → post y state) :
    Does certificate (orFail x) state post := by
  cases x with
  | none => exact at_state.fail
  | some y => exact does_pure (h y rfl)

theorem getThread {post : Thread → Running → Prop} (h : post thread state) :
    Does failing Execution.thread state post :=
  does_bind <| does_get <| does_pure <| at_state.thread_eq.symm ▸ h

theorem setThread {changed : Thread} {post : Unit → Running → Prop}
    (h : ∀ after, At certificate after modules pc changed internal → post () after) :
    Does failing (setThread changed) state post := by
  obtain ⟨program, modules_eq, pc_eq, -, internal_eq, recovery⟩ := at_state
  refine does_bind <| does_get ?_
  split
  · rename_i none
    exact does_set <| h _ ⟨program, modules_eq, pc_eq, by unfold Running.active; rw [none],
      internal_eq, fun _ h => by rw [none] at h; cases h⟩
  · rename_i place some
    exact does_set <| h _ ⟨program, modules_eq, pc_eq, by unfold Running.active; rw [some]; rfl,
      internal_eq, fun place h => ⟨List.cons_ne_nil _ _, (recovery place h).2⟩⟩

theorem push {value : Value} {post : Unit → Running → Prop}
    (h : ∀ after, At certificate after modules pc ⟨value :: thread.values, thread.frames⟩ internal →
      post () after) : Does failing (push value) state post :=
  does_bind <| at_state.getThread <| at_state.setThread h

theorem goTo {next : ProgramCounter} {post : Unit → Running → Prop}
    (h : ∀ after, At certificate after modules next thread internal → post () after) :
    Does failing (goTo next) state post :=
  does_bind <| does_get <| does_set <| h _ { at_state with pc_eq := rfl }

theorem setInternal {changed : List Value} {post : Unit → Running → Prop}
    (h : ∀ after, At certificate after modules pc thread changed → post () after) :
    Does failing (set { state with internalStack := changed }) state post :=
  does_set <| h _ { at_state with internal_eq := rfl }

theorem setGlobalState {changed : GlobalState} {post : Unit → Running → Prop}
    (h : ∀ after, At certificate after modules pc thread internal → post () after) :
    Does failing (set { state with globalState := changed }) state post :=
  does_set <| h _ { at_state with pc_eq := at_state.pc_eq }

theorem getModule {post : Module → Running → Prop} {module : Module}
    (found : modules[pc.module.toNat]? = some module) (h : post module state) :
    Does failing Execution.module state post :=
  does_bind <| does_get <| does_orInvalid
    (by rw [at_state.modules_eq, at_state.pc_eq]; exact found) h

theorem setModule {changed : Module} {types : ModuleCertificate} {post : Unit → Running → Prop}
    (found : certificate.modules[pc.module.toNat]? = some types)
    (valid : types.Valid certificate changed)
    (h : ∀ after, At certificate after (modules.set pc.module.toNat changed) pc thread internal →
      post () after) : Does failing (setModule changed) state post := by
  have set : ∀ {l : List ModuleCertificate} {l' : List Module} {i : Nat},
      List.Forall₂ (ModuleCertificate.Valid certificate) l l' → l[i]? = some types →
        List.Forall₂ (ModuleCertificate.Valid certificate) l (l'.set i changed) := by
    intro l l' i all found
    induction all generalizing i with
    | nil => cases found
    | cons r rest ih =>
      cases i with
      | zero =>
        cases found
        exact .cons valid rest
      | succ i => exact .cons r (ih found)
  refine does_bind <| does_get <| does_set <| h _ { at_state with
    program := ⟨set at_state.program.modules found, at_state.program.start⟩
    modules_eq := ?_ }
  dsimp only
  rw [at_state.modules_eq, at_state.pc_eq]

end At

section Stack

variable {value : Value} {values : List Value} {frames : List Frame}

theorem At.pop {post : Value → Running → Prop}
    (at_state : At certificate state modules pc ⟨value :: values, frames⟩ internal)
    (h : ∀ after, At certificate after modules pc ⟨values, frames⟩ internal → post value after) :
    Does failing pop state post :=
  does_bind <| at_state.getThread <| does_bind <| at_state.setThread fun _ at_after =>
    does_pure <| h _ at_after

theorem At.popI32 {x : BitVec 32} {post : BitVec 32 → Running → Prop}
    (at_state : At certificate state modules pc ⟨.i32 x :: values, frames⟩ internal)
    (h : ∀ after, At certificate after modules pc ⟨values, frames⟩ internal → post x after) :
    Does failing (popInteger .w32) state post :=
  does_bind <| at_state.pop fun _ at_after => does_pure <| h _ at_after

theorem At.popI64 {x : BitVec 64} {post : BitVec 64 → Running → Prop}
    (at_state : At certificate state modules pc ⟨.i64 x :: values, frames⟩ internal)
    (h : ∀ after, At certificate after modules pc ⟨values, frames⟩ internal → post x after) :
    Does failing (popInteger .w64) state post :=
  does_bind <| at_state.pop fun _ at_after => does_pure <| h _ at_after

theorem At.popInteger {width : Width} {post : BitVec width.bits → Running → Prop}
    (at_state : At certificate state modules pc ⟨value :: values, frames⟩ internal)
    (typed : value.HasType width.type)
    (h : ∀ x after, At certificate after modules pc ⟨values, frames⟩ internal → post x after) :
    Does failing (Execution.popInteger width) state post := by
  cases width
  · obtain ⟨x, rfl⟩ := typed.i32
    exact at_state.popI32 (h x)
  · obtain ⟨x, rfl⟩ := typed.i64
    exact at_state.popI64 (h x)

theorem At.pushInteger {width : Width} {x : BitVec width.bits} {post : Unit → Running → Prop}
    (at_state : At certificate state modules pc ⟨values, frames⟩ internal)
    (h : ∀ value after, value.HasType width.type →
      At certificate after modules pc ⟨value :: values, frames⟩ internal → post () after) :
    Does failing (pushInteger width x) state post := by
  cases width <;> exact at_state.push fun after at_after => h _ after (.inl rfl) at_after

theorem At.getFrame {frame : Frame} {post : Frame → Running → Prop}
    (at_state : At certificate state modules pc ⟨values, frame :: frames⟩ internal)
    (h : post frame state) : Does failing Execution.frame state post :=
  does_bind <| at_state.getThread <| does_orInvalid rfl h

theorem At.pushCall {caller internals : Index} {post : Unit → Running → Prop}
    (at_state : At certificate state modules pc ⟨values, frames⟩ internal)
    (h : ∀ after, At certificate after modules pc
      ⟨.i32 internals :: .i32 caller :: .internalRef pc :: values, frames⟩ internal →
        post () after) : Does failing (pushCall caller internals) state post := by
  refine does_bind <| does_get <| does_bind ?_
  rw [at_state.pc_eq]
  exact at_state.push fun _ h1 => does_bind <| h1.push fun _ h2 => h2.push h

theorem At.callForCaller {number function : Index} {frame : Frame} {post : Unit → Running → Prop}
    (at_state : At certificate state modules pc ⟨values, frame :: frames⟩ internal)
    (h : ∀ after, At certificate after modules ⟨number, function, 0⟩
      ⟨.i32 frame.callerModuleInternals :: .i32 frame.callerModule :: .internalRef pc :: values,
        frame :: frames⟩ internal → post () after) :
    Does failing (callForCaller number function) state post :=
  does_bind <| at_state.getFrame <| does_bind <| at_state.pushCall fun _ h1 => h1.goTo h

theorem does_push {value : Value} {post : Unit → Running → Prop} (h : ∀ after, post () after) :
    Does failing (push value) state post := by
  refine does_bind <| does_bind <| does_get <| does_pure <| does_bind <| does_get ?_
  split <;> exact does_set (h _)

end Stack

/--
A machine whose running thread can go on is typed.
-/
theorem At.typed (at_state : At certificate state modules pc thread internal)
    (h : certificate.ThreadTyped pc internal thread) : (Machine.running state).Typed certificate := by
  obtain ⟨program, rfl, rfl, rfl, rfl, recovery⟩ := at_state
  exact ⟨program, h, recovery⟩

end Execution

end Blanc.Nitro
