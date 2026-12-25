import Blanc.Nitro.Check.Code
import Blanc.Nitro.Check.Grow

/-!
# The check of a running machine is right

`gives_view` and `gives_running` put the parts together: once the instruction is `Carried`, what the
programs return for a running machine is the commitment of the machine that the rule gives, and they
return something for an honest proof.
-/

namespace Blanc.Nitro.Check

open Jaune

theorem Gives.require {α : Type} {mode : Mode} {holds : Prop} [Decidable holds]
    {next : Unit → Reading α} {good : α → Proof → Prop} {proof : Proof} (true : holds)
    (rest : Gives mode good (next () proof)) :
    Gives mode good ((Reading.require holds >>= next) proof) := by
  unfold Reading.require
  rw [ite_eq_left true]
  exact rest

/-- A view shows a machine, and as much of it as an honest party shows if the proof is honest. -/
structure Opened (mode : Mode) (view : View) (state : Running) : Prop where
  shows : view.Shows state
  enough : mode.honest → min 3 state.active.values.length ≤ view.values.shown.length
  frame : mode.honest → view.frames.top = none → state.active.frames = []
  internal : mode.honest → min 1 state.internalStack.length ≤ view.internal.shown.length

/-- The machine is no larger than what the programs can read. -/
structure Sized (state : Running) (module : Module) (code : Function) : Prop where
  modules : state.modules.length ≤ 2 ^ 32
  memory : module.memory.content.length < 2 ^ 64
  functions : module.functions.length < 2 ^ 32
  code : code.length < 2 ^ 32

/-- The machine set to go on with the next instruction. -/
def advanced (state : Running) : Running :=
  { state with pc := { state.pc with instruction := state.pc.instruction + 1 } }

theorem View.Shows.advanced {view : View} {state : Running} (h : view.Shows state) :
    View.Shows { view with pc := { view.pc with instruction := view.pc.instruction + 1 } }
      (advanced state) :=
  { h with
    pc := by
      rw [h.pc]
      rfl
    otherValues := ⟨h.otherValues.inactive, h.otherValues.rest⟩
    otherFrames := ⟨h.otherFrames.inactive, h.otherFrames.rest⟩ }

theorem Reading.Grows.instruction {pc : ProgramCounter} {root : Hash32} :
    Grows (instruction pc root) :=
  instructions.bind fun _ => path.bind fun _ => path.bind fun _ => orRefuse.bind fun _ =>
    orRefuse.bind fun _ => folded.bind fun _ => compare.bind fun _ => orRefuse

theorem Reading.Grows.execute {context : Context} {code : RawInstruction} {view : View}
    {shown : ModuleView} {path : List Hash32} :
    Grows (execute context code view shown path) := by
  intro proof hash proof' ran
  obtain ⟨known, -, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨answer, left⟩, one, ran⟩ := Option.bind_eq_some_iff.mp ran
  have kept := Run.Grows.run known _ _ _ one
  cases answer with
  | ok _ =>
    obtain ⟨whole, -, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    exact kept
  | error halt =>
    cases halt <;>
    · obtain ⟨whole, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      cases ran
      exact kept

/-- What the rule does for a step, in parts. -/
theorem next_eq {setting : Setting} {supply : Supply} {state : Running} {after : Machine}
    {instruction : Instruction} (here : state.instruction = some instruction)
    (rule : state.next setting supply = some after) :
    (state.recovery.isSome → state.cothreads ≠ []) ∧ state.pc.instruction.toNat + 1 < 2 ^ 32 ∧
      ∃ result last,
      (instruction.execute setting supply).run.run (advanced state) = some (result, last) ∧
        after = match result with
          | .ok _ => .running last
          | .error .finish => .finished last.globalState
          | .error .failure => last.afterFailure := by
  unfold Running.next at rule
  obtain ⟨_, guarded, rule⟩ := Option.bind_eq_some_iff.mp rule
  have thread : state.recovery.isSome → state.cothreads ≠ [] := by
    unfold guard at guarded
    split at guarded
    · assumption
    · cases guarded
  rw [here] at rule
  obtain ⟨_, known, rule⟩ := Option.bind_eq_some_iff.mp rule
  cases known
  obtain ⟨⟨result, last⟩, ran, rule⟩ := Option.bind_eq_some_iff.mp rule
  dsimp only at ran
  have small : state.pc.instruction.toNat + 1 < 2 ^ 32 := by
    refine Decidable.byContradiction fun big => ?_
    have none : Execution.addIndex state.pc.instruction 1 = Execution.invalid := by
      unfold Execution.addIndex
      exact ite_eq_right big
    rw [none] at ran
    cases ran
  have some : Execution.addIndex state.pc.instruction 1 = pure (state.pc.instruction + 1) := by
    unfold Execution.addIndex
    exact ite_eq_left small
  rw [some] at ran
  refine ⟨thread, small, result, last, ran, ?_⟩
  cases result with
  | ok _ => exact (Option.some.inj rule).symm
  | error halt => cases halt <;> exact (Option.some.inj rule).symm

/-- The other way round. -/
theorem next_of {setting : Setting} {supply : Supply} {state last : Running}
    {instruction : Instruction} {result : Except Halt Unit}
    (thread : state.recovery.isSome → state.cothreads ≠ [])
    (here : state.instruction = some instruction)
    (small : state.pc.instruction.toNat + 1 < 2 ^ 32)
    (ran : (instruction.execute setting supply).run.run (advanced state) = some (result, last)) :
    state.next setting supply = some (match result with
      | .ok _ => .running last
      | .error .finish => .finished last.globalState
      | .error .failure => last.afterFailure) := by
  have some : Execution.addIndex state.pc.instruction 1 = pure (state.pc.instruction + 1) := by
    unfold Execution.addIndex
    exact ite_eq_left small
  unfold Running.next
  refine Option.bind_eq_some_iff.mpr ⟨(), by
    unfold guard
    exact ite_eq_left thread, ?_⟩
  rw [here]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rw [some]
  refine Option.bind_eq_some_iff.mpr ⟨(result, last), ran, ?_⟩
  cases result with
  | ok _ => rfl
  | error halt => cases halt <;> rfl

/-! ## After a failure -/

theorem place_number (pc : ProgramCounter) : place pc.number = pc := by
  have := pc.module.isLt
  have := pc.function.isLt
  have := pc.instruction.isLt
  obtain ⟨module, function, instruction⟩ := pc
  unfold place ProgramCounter.number
  dsimp only at *
  congr 1 <;> refine BitVec.eq_of_toNat_eq ?_ <;> rw [BitVec.toNat_ofNat] <;> omega

/-- If a cothread fails, the view is that of the main thread, which goes on. -/
theorem View.Shows.switched {view : View} {state : Running} (h : view.Shows state)
    {pc : ProgramCounter} (recovery : state.recovery = some pc) :
    ∃ switched, view.switch = some switched ∧
      View.Shows { switched with pc := pc, recovery := absent }
        { state with pc, recovery := none } := by
  have inside : state.recovery.isSome := by rw [recovery]; rfl
  obtain ⟨newest, others, eq⟩ := List.exists_cons_of_ne_nil (h.thread inside)
  have active : state.active = newest := by
    unfold Running.active
    rw [recovery, eq]
    rfl
  have values := h.otherValues.inactive
  have frames := h.otherFrames.inactive
  unfold idle at values frames
  rw [recovery] at values frames
  obtain ⟨mainValues, mainFrames⟩ := h.main inside
  have present : ¬ (view.otherFrames.inactive = absent ∨ view.otherValues.inactive = absent) := by
    rintro (empty | empty)
    · rw [empty] at frames
      exact mainFrames frames.symm
    · rw [empty] at values
      exact mainValues values.symm
  refine ⟨_, ite_eq_right present, ?_⟩
  · exact
      { thread := fun none => nomatch none
        main := fun none => nomatch none
        values := ⟨[], state.main.values, rfl, rfl, values⟩
        otherValues := ⟨by
          refine (Commitment.toBytes_digest (Window.length_commitment _)).trans
            (h.values.commitment.trans ?_)
          unfold idle
          dsimp only
          rw [active, eq]
          rfl, h.otherValues.rest⟩
        internal := h.internal
        frames := frames
        otherFrames := ⟨by
          refine (Commitment.toBytes_digest (Frames.length_commitment _)).trans
            (h.frames.commitment.trans ?_)
          unfold idle
          dsimp only
          rw [active, eq]
          rfl, h.otherFrames.rest⟩
        globalState := h.globalState
        pc := rfl
        recovery := rfl
        modules := h.modules }

/-- A view that shows a machine has the commitment of the machine, if one of its hashes is not the
value for an empty place. -/
theorem View.Shows.gives {mode : Mode} {view : View} {state : Running} (h : view.Shows state)
    (within : mode.honest → (Machine.running state).commitment.Within mode.strings) :
    match view.commitment with
    | none => ¬ mode.honest
    | some whole => whole.bytes = (Machine.running state).commitment.bytes := by
  cases made : view.commitment with
  | some whole => exact h.commitment made
  | none =>
    intro honest
    have within := (within honest).content.left.right
    have := h.commitment_isSome fun thread which => by
      rcases which with rfl | rfl
      · exact ⟨valuesHash_ne_absent mode.clear
            (active_within (hash := Thread.valuesHash) h.thread within.left.left),
          framesHash_ne_absent mode.clear
            (active_within (hash := Thread.framesHash) h.thread within.right)⟩
      · exact ⟨valuesHash_ne_absent mode.clear
            (main_within (hash := Thread.valuesHash) within.left.left),
          framesHash_ne_absent mode.clear (main_within (hash := Thread.framesHash) within.right)⟩
    rw [made] at this
    cases this

theorem afterFailure_main {view : View} (recovery : view.recovery = absent) :
    view.afterFailure = some (stopped "Machine errored:" view.globalState) := ite_eq_left recovery

theorem afterFailure_cothread {view switched : View} {pc : ProgramCounter}
    (recovery : view.recovery = pc.number.toU256) (same : view.switch = some switched) :
    view.afterFailure = View.commitment { switched with pc := pc, recovery := absent } := by
  have number : view.recovery.toNat = pc.number := by
    rw [recovery, U256.toNat_toU256_of_lt (Nat.lt_of_lt_of_le (pc_number_lt pc) (by decide))]
  have present : view.recovery ≠ absent := by
    rw [recovery]
    exact recovery_ne_absent pc
  unfold View.afterFailure
  rw [ite_eq_right present, same, number, place_number]
  exact ite_eq_left (pc_number_lt pc)

theorem View.Shows.afterFailure {mode : Mode} {view : View} {state : Running}
    (h : view.Shows state)
    (within : mode.honest → state.afterFailure.commitment.Within mode.strings) :
    match view.afterFailure with
    | none => ¬ mode.honest
    | some whole => whole.bytes = state.afterFailure.commitment.bytes := by
  have word := h.recovery
  cases recovery : state.recovery with
  | none =>
    rw [recovery] at word
    have eq : state.afterFailure = .errored state.globalState := by
      unfold Running.afterFailure
      rw [recovery]
    rw [afterFailure_main word, eq]
    exact keccak_congr (append_congr rfl h.globalState)
  | some pc =>
    rw [recovery] at word
    obtain ⟨switched, same, shows⟩ := h.switched recovery
    have eq : state.afterFailure = .running { state with pc, recovery := none } := by
      unfold Running.afterFailure
      rw [recovery]
    rw [afterFailure_cothread word same]
    rw [eq] at within ⊢
    exact shows.gives within

/-! ## A step of a running machine -/

/-- The proof bytes of an honest party after the machine, where `extra` is what the instruction
shows. -/
def shownStep (state : Running) (module : Module) (extra : Bytes) : Bytes :=
  (shownModule state.modules state.pc.module.toNat module).bytes ++
    ((shownInstruction state.pc module).bytes ++ extra)

theorem length_after (machine : Machine) : machine.commitment.bytes.length = 32 := by
  cases machine <;> exact Commitment.length_keccak _

variable {mode : Mode} {context : Context} {supplies : Supply → Prop} {extra : Bytes}
  {state : Running}
  {module : Module} {code : Function} {instruction : Instruction}

/-- The hash is that of the machine that the rule gives, for one of these supplies. -/
def Next (context : Context) (supplies : Supply → Prop) (state : Running) (hash : Hash32)
    (_ : Proof) : Prop :=
  ∃ supply, supplies supply ∧ ∃ after, state.next context.setting supply = some after ∧
    hash.toBytes = after.commitment.bytes

/-- The last part: the instruction is carried out and the machine is hashed. -/
theorem gives_execute
    (within' : mode.honest → ∀ supply after, supplies supply →
      state.next context.setting supply = some after → after.commitment.Within mode.strings)
    (here : state.instruction = some instruction)
    (small : state.pc.instruction.toNat + 1 < 2 ^ 32)
    (carried : CarriedBy mode context supplies extra (advanced state) instruction)
    {view : View} {shown : ModuleView} {path : List Hash32} (opened : Opened mode view state)
    (moduleHere : state.modules[state.pc.module.toNat]? = some module) (shows : shown.Shows module)
    (path_eq : path = beside "Module merkle tree:" (moduleLeaf state)
      (Nat.clog 2 state.modules.length) 0 state.pc.module.toNat)
    {proof : Proof} (rest : mode.honest → proof.rest = extra) :
    Gives mode (Next context supplies state)
      (Reading.execute context (rawInstruction instruction)
        { view with pc := { view.pc with instruction := view.pc.instruction + 1 } } shown path
        proof) := by
  obtain ⟨known, opcode, follows⟩ := carried
  have start : Popped mode (advanced state)
      extra 0
      { view := { view with pc := { view.pc with instruction := view.pc.instruction + 1 } },
        module := shown, modulePath := path, proof } (advanced state) :=
    { stands := ⟨opened.shows.advanced, module, moduleHere, shows, path_eq⟩
      state := (popped_zero (state := advanced state) opened.shows.thread).symm
      enough := fun honest => (opened.enough honest).trans_eq (Nat.zero_add _).symm
      frame := opened.frame
      internal := opened.internal
      extra := rest }
  have done := follows _ start
  unfold Reading.execute
  rw [show operation (rawInstruction instruction).opcode = some known from opcode]
  change Gives mode _ (Option.bind ((known.run context instruction.argument.digest).run.run _) _)
  cases h : (known.run context instruction.argument.digest).run.run
      { view := { view with pc := { view.pc with instruction := view.pc.instruction + 1 } },
        module := shown, modulePath := path, proof } with
  | none =>
    rw [h] at done
    exact done
  | some r =>
    obtain ⟨answer, left⟩ := r
    rw [h] at done
    dsimp only at done
    -- What is hashed in the end is the commitment of the machine after the step.
    have finish : ∀ {made : Option Commitment}, (mode.Fair left.proof →
        ∃ supply, supplies supply ∧ ∃ after, state.next context.setting supply = some after ∧
          match made with
          | none => ¬ mode.honest
          | some whole => whole.bytes = after.commitment.bytes) →
        Gives mode (Next context supplies state)
          (made.bind fun whole => some (whole.digest, left.proof)) := by
      intro made same
      cases made with
      | none =>
        intro honest
        obtain ⟨_, -, _, -, no⟩ := same fun no => absurd honest no
        exact no honest
      | some whole =>
        intro fair
        obtain ⟨supply, among, after, rule, same⟩ := same fair
        have same : whole.bytes = after.commitment.bytes := same
        exact ⟨supply, among, after, rule,
          (Commitment.toBytes_digest (same ▸ length_after after)).trans same⟩
    cases answer with
    | ok _ =>
      refine finish (made := left.view.commitment) fun fair => ?_
      obtain ⟨supply, among, result, last, ran, same⟩ := done fair
      have rule := next_of opened.shows.thread here small ran
      cases result with
      | ok _ => exact ⟨supply, among, _, rule, View.Shows.gives same fun honest =>
          within' honest _ _ among rule⟩
      | error _ => exact same.elim
    | error halt =>
      cases halt with
      | finish =>
        refine finish (made := some (stopped "Machine finished:" left.view.globalState))
          fun fair => ?_
        obtain ⟨supply, among, result, last, ran, same⟩ := done fair
        have rule := next_of opened.shows.thread here small ran
        cases result with
        | ok _ => exact same.elim
        | error _ =>
          obtain ⟨rfl, shows⟩ := same
          exact ⟨supply, among, _, rule, keccak_congr (append_congr rfl shows.globalState)⟩
      | failure =>
        refine finish (made := left.view.afterFailure) fun fair => ?_
        obtain ⟨supply, among, result, last, ran, same⟩ := done fair
        have rule := next_of opened.shows.thread here small ran
        cases result with
        | ok _ => exact same.elim
        | error _ =>
          obtain ⟨rfl, shows⟩ := same
          exact ⟨supply, among, _, rule, shows.afterFailure fun honest =>
            within' honest _ _ among rule⟩

/-- A step of a running machine, from its view on. -/
theorem gives_running {step : Nat} (early : step ≠ lastStep) (bounded : step + 1 < 2 ^ 256)
    (within : (Machine.running state).commitment.Within mode.strings)
    (within' : mode.honest → ∀ supply after, supplies supply →
      state.next context.setting supply = some after → after.commitment.Within mode.strings)
    (moduleHere : state.modules[state.pc.module.toNat]? = some module)
    (codeHere : module.functions[state.pc.function.toNat]? = some code)
    (next : code[state.pc.instruction.toNat]? = some instruction) (sized : Sized state module code)
    (small : state.pc.instruction.toNat + 1 < 2 ^ 32)
    (carried : CarriedBy mode context supplies extra (advanced state) instruction)
    {view : View} (opened : Opened mode view state) {proof : Proof}
    (honest : mode.honest → proof.rest = shownStep state module extra) :
    Gives mode (Next context supplies state)
      (Reading.running context step view proof) := by
  have here : state.instruction = some instruction := by
    unfold Running.instruction
    rw [moduleHere]
    change (module.functions[state.pc.function.toNat]? >>= fun f => _) = _
    rw [codeHere]
    exact next
  have rootWithin : (modulesRoot state.modules).Within mode.strings := within.content.right.right
  have moduleWithin : module.commitment.Within mode.strings := by
    have small := lt_pow_clog (List.getElem?_eq_some_iff.mp moduleHere).1
    have := merkleNode_within (tag := "Module merkle tree:")
      (leaf := leafAt (state.modules.map Module.commitment)) (height := 0) (index := 0)
      (count := Nat.clog 2 state.modules.length) (strings := mode.strings) (by
        unfold modulesRoot merkleRoot at rootWithin
        rwa [List.length_map, ← Nat.zero_add (Nat.clog 2 state.modules.length)] at rootWithin)
      _ small
    rw [Nat.mul_zero, Nat.zero_add] at this
    have eq : leafAt (state.modules.map Module.commitment) state.pc.module.toNat =
        module.commitment := by
      rw [leafAt, List.getD_eq_getElem?_getD, List.getElem?_map, moduleHere]
      rfl
    exact eq ▸ this
  have split : Reading.running context step view = ((do
      let module ← Reading.module
      let path ← openLeaf "Module merkle tree:" view.pc.module.toNat module.commitment view.modules
      return (module, path) : Reading _) >>= fun r => do
        let instruction ← Reading.instruction view.pc r.1.functions
        Reading.require (view.pc.instruction.toNat + 1 < 2 ^ 32)
        Reading.execute context instruction
          { view with pc := { view.pc with instruction := view.pc.instruction + 1 } } r.1 r.2) := by
    unfold Reading.running
    rw [ite_eq_right early]
    unfold Reading.require
    rw [ite_eq_left bounded]
    simp only [bind_assoc, pure_bind]
  rw [split]
  refine Gives.bind (gives_module rootWithin opened.shows.modules
    (by rw [opened.shows.pc]; exact moduleHere) sized.memory sized.modules fun mine => by
      rw [honest mine, opened.shows.pc]
      rfl) (fun r proof' got => ?_) fun _ => .bind .instruction fun _ => .bind .require fun _ =>
        .execute
  obtain ⟨shown, path⟩ := r
  obtain ⟨shows, path_eq, rest⟩ := got
  rw [opened.shows.pc] at path_eq
  refine Gives.bind (gives_instruction (moduleWithin.content.right.left.left.right) shows.functions
    (by rw [opened.shows.pc]; exact codeHere) (by rw [opened.shows.pc]; exact next) sized.functions
    sized.code fun mine => by rw [rest mine, opened.shows.pc]) (fun r proof'' got => ?_)
      fun _ => .bind .require fun _ => .execute
  obtain ⟨rfl, rest⟩ := got
  refine Gives.require (by rw [opened.shows.pc]; exact small) ?_
  exact gives_execute within' here small carried opened moduleHere shows path_eq rest

/-- The view of a running machine that a proof gives. -/
theorem gives_view (within : (Machine.running state).commitment.Within mode.strings)
    (thread : state.recovery.isSome → state.cothreads ≠ []) {before : Hash32}
    (same : before.toBytes = (Machine.running state).commitment.bytes) {proof : Proof}
    {left : Bytes} (honest : mode.honest → proof.rest = (shownValues 3 state.active.values ++
      state.waiting Thread.valuesHash ++ shownValues 1 state.internalStack ++
      state.active.shownFrames ++ state.waiting Thread.framesHash ++ state.rest).bytes ++ left) :
    Gives mode (fun view proof' => Opened mode view state ∧ (mode.honest → proof'.rest = left))
      ((do
        let view ← Reading.view
        Reading.compare (← Reading.orRefuse view.commitment) before.toBytes
        return view : Reading View) proof) := by
  have parts := within.content.left.right
  by_cases mine : mode.honest
  · have shows := honestView_shows thread fun _ =>
      ⟨valuesHash_ne_absent mode.clear (main_within (hash := Thread.valuesHash) parts.left.left),
        framesHash_ne_absent mode.clear (main_within (hash := Thread.framesHash) parts.right)⟩
    have made := shows.gives fun _ => within
    cases whole : (honestView state).commitment with
    | none =>
      rw [whole] at made
      exact absurd mine made
    | some commitment =>
      rw [whole] at made
      have reads := Reads.view.bind (text' := []) (next := fun view => do
          Reading.compare (← Reading.orRefuse view.commitment) before.toBytes
          return view)
        ((Reads.orRefuse whole).bind (text' := []) ((Reads.compare (made.trans same.symm)).bind
          (text' := []) (next := fun _ => pure (honestView state)) (.pure _)))
      rw [List.append_nil] at reads
      obtain ⟨proof', ran, rest⟩ := reads proof left (honest mine)
      rw [ran]
      refine fun _ => ⟨⟨shows, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩, fun _ => rest⟩
      · show _ ≤ ((state.active.values.take 3).map raw).length
        rw [List.length_map, List.length_take]
      · show (honestFrames state.active.frames).top = none → _
        cases state.active.frames with
        | nil => exact fun _ => rfl
        | cons _ _ => exact fun none => nomatch none
      · show _ ≤ ((state.internalStack.take 1).map raw).length
        rw [List.length_map, List.length_take]
  · unfold Gives
    split
    · exact mine
    · rename_i view proof' ran
      intro fair
      refine ⟨⟨?_, fun h => absurd h mine, fun h => absurd h mine, fun h => absurd h mine⟩,
        fun h => absurd h mine⟩
      obtain ⟨⟨view, proof1⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨whole, proof2⟩, made, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨_, proof3⟩, compared, ran⟩ := Option.bind_eq_some_iff.mp ran
      cases ran
      obtain ⟨made, -⟩ := orRefuse_eq made
      obtain ⟨equal, among⟩ := compare_eq compared
      exact View.shows (mode.apart mine) mode.clear thread made (fair.within mine among) within
        (equal.trans same)

end Blanc.Nitro.Check
