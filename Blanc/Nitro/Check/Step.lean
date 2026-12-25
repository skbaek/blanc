import Blanc.Nitro.Check.Current
import Blanc.Nitro.Check.Whole

/-!
# A step of any machine

`gives_step` puts the three kinds of machine together. What it asks of the instruction is
`CarriedBy`.
-/

namespace Blanc.Nitro.Check

open Jaune

variable {mode : Mode} {context : Context} {supplies : Supply → Prop} {step : Nat}

/-- Where the rule is defined, there is a module, a function and an instruction. -/
theorem defined_parts {setting : Setting} {supply : Supply} {state : Running} {after : Machine}
    (rule : state.next setting supply = some after) :
    ∃ module code instruction,
      state.modules[state.pc.module.toNat]? = some module ∧
      module.functions[state.pc.function.toNat]? = some code ∧
      code[state.pc.instruction.toNat]? = some instruction ∧
      state.pc.instruction.toNat + 1 < 2 ^ 32 ∧
      ∃ result last, (instruction.execute setting supply).run.run (advanced state) =
        some (result, last) := by
  have found := rule
  unfold Running.next at found
  obtain ⟨instruction, here, -⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨module, moduleHere, there⟩ := Option.bind_eq_some_iff.mp here
  obtain ⟨code, codeHere, next⟩ := Option.bind_eq_some_iff.mp there
  obtain ⟨small, result, last, ran, -⟩ := next_eq here rule
  exact ⟨module, code, instruction, moduleHere, codeHere, next, small, result, last, ran⟩

/-- A machine that the rule gives a next one for has the thread that runs. -/
theorem next_running {setting : Setting} {supply : Supply} {state : Running} {after : Machine}
    (rule : (Machine.running state).next setting step supply = some after) :
    state.recovery.isSome → state.cothreads ≠ [] := by
  unfold Machine.next at rule
  split at rule
  · cases rule
  · obtain ⟨_, guarded, -⟩ := Option.bind_eq_some_iff.mp rule
    unfold guard at guarded
    split at guarded
    · assumption
    · cases guarded

/-- The rule for a running machine that has the thread that runs. -/
theorem next_running_eq {setting : Setting} {supply : Supply} {state : Running}
    (thread : state.recovery.isSome → state.cothreads ≠ []) (early : step ≤ lastStep) :
    (Machine.running state).next setting step supply =
      if step = lastStep then some (.errored state.globalState) else state.next setting supply := by
  unfold Machine.next
  rw [ite_eq_right (Nat.not_lt_of_le early)]
  dsimp only
  unfold guard
  rw [ite_eq_left thread]
  rfl

/-- The machines that are asked about are standing. -/
theorem standing_of {state : Running} (thread : state.recovery.isSome → state.cothreads ≠ [])
    (wellFormed : (Machine.running state).WellFormed)
    (indices : mode.honest → (Machine.running state).IndicesFit)
    (own : (Machine.running state).commitment.Within mode.own) : Standing mode (advanced state) where
  thread := thread
  modules := wellFormed
  sizes := fun honest => (indices honest).1
  locals := fun honest frame mem => (indices honest).2 _ (by
    change state.active ∈ _
    unfold Running.active
    split
    · exact List.mem_cons_self
    · cases eq : state.cothreads with
      | nil => exact List.mem_cons_self
      | cons top below => exact List.mem_cons_of_mem _ List.mem_cons_self) frame mem
  threads := own.content.left.right
  rest := by
    have within := own.content.right
    unfold Running.rest at within ⊢
    exact ((within.left.left.left.append (.raw _)).append within.left.right).append
      within.right

/-! ## The machine before the step -/

/-- The first part of the check: the status and the view of the machine, compared with the hash. -/
def opening (before : Hash32) : Reading (Nat × View) := do
  let status ← Reading.number 1
  let view ← Reading.view
  Reading.compare (← Reading.orRefuse (shownHash view status)) before.toBytes
  return (status, view)

theorem step_opening (before : Hash32) : Reading.step context step before =
    opening before >>= fun r => afterwards context step r.2 r.1 := by
  rw [step_eq]
  unfold opening
  simp only [bind_assoc, pure_bind]

/-- What the comparison with the hash settles. -/
theorem opening_shown {before : Hash32} {proof proof' : Proof} {r : Nat × View}
    (mine : ¬ mode.honest) (ran : opening before proof = some (r, proof')) (fair : mode.Fair proof') :
    ∃ whole, shownHash r.2 r.1 = some whole ∧ whole.Within mode.strings ∧
      whole.bytes = before.toBytes := by
  obtain ⟨⟨status, proof1⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨view, proof2⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨whole, proof3⟩, made, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, proof4⟩, compared, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  obtain ⟨equal, among⟩ := compare_eq compared
  exact ⟨whole, (orRefuse_eq made).1, fair.within mine among, equal⟩

/-- The opening of the honest proof. -/
theorem Reads.opening {before : Hash32} {status : Nat} {view : View} {whole : Commitment}
    {text : Bytes} (small : status < 256 ^ 1) (reads : Reads Reading.view text view)
    (made : shownHash view status = some whole) (same : whole.bytes = before.toBytes) :
    Reads (Check.opening before) ((Nitro.number 1 status).bytes ++ text) (status, view) := by
  have rest := reads.bind (text' := []) (next := fun view => do
      Reading.compare (← Reading.orRefuse (shownHash view status)) before.toBytes
      return (status, view))
    ((Reads.orRefuse made).bind (text' := []) ((Reads.compare same).bind (text' := []) (.pure _)))
  rw [List.append_nil] at rest
  exact (Reads.number (size := 1) small).bind rest

/-- A machine that has stopped: the hash is that of its global state. -/
theorem gives_opening_stopped {finished : Bool} {state : GlobalState} {machine : Machine}
    (kind : machine = if finished then .finished state else .errored state)
    (within : ¬ mode.honest → machine.commitment.Within mode.strings)
    {before : Hash32} (same : before.toBytes = machine.commitment.bytes) {proof : Proof}
    (honest : mode.honest → proof.rest = (shownStopped (statusOf machine) state).bytes) :
    Gives mode (fun r proof' => (r.1 = statusOf machine ∧
        r.2.globalState.toBytes = state.commitment.bytes) ∧
        (mode.honest → proof'.rest = state.encoding.bytes)) (opening before proof) := by
  by_cases mine : mode.honest
  · have made : shownHash (zeroView state.commitment.digest) (statusOf machine) =
        some (stopped (if finished then "Machine finished:" else "Machine errored:")
          state.commitment.digest) := by
      rw [kind]
      cases finished <;> rfl
    have hash := Commitment.toBytes_digest (Commitment.length_keccak
      ("Global state:" ++ state.encoding))
    have reads := Reads.opening (before := before) (status := statusOf machine) (by
      rw [kind]
      cases finished
      · exact (by decide : 2 < 256 ^ 1)
      · exact (by decide : 1 < 256 ^ 1)) (Reads.zeroView state) made (by
        rw [same, kind]
        cases finished <;> exact keccak_congr (append_congr rfl hash))
    obtain ⟨proof', ran, rest⟩ := reads proof state.encoding.bytes (by
      rw [honest mine]
      unfold shownStopped
      simp only [Commitment.bytes_append, List.append_assoc])
    rw [ran]
    exact fun _ => ⟨⟨rfl, hash⟩, fun _ => rest⟩
  · unfold Gives
    split
    · exact mine
    · rename_i r proof' ran
      intro fair
      obtain ⟨whole, made, held, equal⟩ := opening_shown mine ran fair
      have status := status_eq (mode.apart mine) made held (within mine) (equal.trans same)
      refine ⟨⟨status, ?_⟩, fun h => absurd h mine⟩
      have within := within mine
      rw [status, kind] at made
      rw [kind] at within same
      cases finished <;> cases made
      · exact stopped_globalState (mode.apart mine) held within (equal.trans same)
      · exact stopped_globalState (mode.apart mine) held within (equal.trans same)

/-- A running machine: the view shows it. -/
theorem gives_opening_running {state : Running}
    (thread : state.recovery.isSome → state.cothreads ≠ [])
    (within : (Machine.running state).commitment.Within mode.strings)
    (present : mode.honest → StacksPresent (.running state))
    {before : Hash32} (same : before.toBytes = (Machine.running state).commitment.bytes)
    {proof : Proof} {left : Bytes} (honest : mode.honest → proof.rest = state.shown.bytes ++ left) :
    Gives mode (fun r proof' => (r.1 = 0 ∧ Opened mode r.2 state) ∧
      (mode.honest → proof'.rest = left)) (opening before proof) := by
  by_cases mine : mode.honest
  · obtain ⟨proof1, ran, rest⟩ := Reads.number (size := 1) (value := 0) (by decide) proof
      ((shownValues 3 state.active.values ++ state.waiting Thread.valuesHash ++
        shownValues 1 state.internalStack ++ state.active.shownFrames ++
        state.waiting Thread.framesHash ++ state.rest).bytes ++ left) (by
          rw [honest mine]
          unfold Running.shown
          simp only [Commitment.bytes_append, List.append_assoc])
    have opened := gives_view within present thread same (proof := proof1) (left := left) fun _ => rest
    have eq : opening before proof = ((do
        let view ← Reading.view
        Reading.compare (← Reading.orRefuse view.commitment) before.toBytes
        return view : Reading View) >>= fun view => pure (0, view)) proof1 := by
      unfold opening
      change Option.bind (Reading.number 1 proof) _ = _
      rw [ran]
      simp only [bind_assoc, pure_bind]
      rfl
    rw [eq]
    exact opened.bind (fun view proof' h => fun _ => ⟨⟨rfl, h.1⟩, h.2⟩) fun _ => .pure
  · unfold Gives
    split
    · exact mine
    · rename_i r proof' ran
      intro fair
      obtain ⟨whole, made, held, equal⟩ := opening_shown mine ran fair
      have status := status_eq (mode.apart mine) made held within (equal.trans same)
      rw [status] at made
      obtain ⟨shows, main⟩ := View.shows (mode.apart mine) (mode.clear mine) thread made held within
        (equal.trans same)
      exact ⟨⟨status, shows, main, fun h => absurd h mine, fun h => absurd h mine,
        fun h => absurd h mine⟩, fun h => absurd h mine⟩

/-! ## The step -/

/-- The step of a machine that has stopped. -/
theorem gives_step_stopped {finished : Bool} {state : GlobalState} {machine : Machine}
    (kind : machine = if finished then .finished state else .errored state)
    (given : ∃ supply, supplies supply) (early : step ≤ lastStep)
    (start : context.start.toBytes = (modulesRoot context.setting.program).bytes)
    (within : machine.commitment.Within mode.strings)
    (present' : mode.honest → ∀ supply after, supplies supply →
      machine.next context.setting step supply = Option.some after →
        StacksPresent after)
    {before : Hash32} (same : before.toBytes = machine.commitment.bytes) {proof : Proof}
    (honest : mode.honest → proof.rest = (shownStopped (statusOf machine) state).bytes) :
    Gives mode (Right context step supplies machine) (Reading.step context step before proof) := by
  rw [step_opening]
  refine (gives_opening_stopped kind (fun _ => within) same honest).bind (fun r proof' h => ?_)
    fun _ => grows_afterwards
  obtain ⟨⟨status, hash⟩, rest⟩ := h
  have eq : afterwards context step r.2 r.1 =
      Reading.halted context step finished r.2.globalState := by
    rw [status, kind]
    cases finished <;> rfl
  rw [eq]
  refine gives_halted early given start kind (fun _ => ?_) present' hash rest
  rw [kind] at within
  cases finished <;> exact within.content.right

/-- The step of a running machine. -/
theorem gives_step_running {state : Running} {extra : Bytes}
    (thread : state.recovery.isSome → state.cothreads ≠ []) (given : ∃ supply, supplies supply)
    (early : step ≤ lastStep) (wellFormed : (Machine.running state).WellFormed)
    (indices : mode.honest → (Machine.running state).IndicesFit)
    (within : (Machine.running state).commitment.Within mode.strings)
    (present : mode.honest → StacksPresent (.running state))
    (present' : mode.honest → ∀ supply after, supplies supply →
      (Machine.running state).next context.setting step supply = Option.some after →
        StacksPresent after)
    (carried : step ≠ lastStep → Present state.main → ∃ module code instruction,
      state.modules[state.pc.module.toNat]? = Option.some module ∧
      module.functions[state.pc.function.toNat]? = Option.some code ∧
      code[state.pc.instruction.toNat]? = Option.some instruction ∧
      state.pc.instruction.toNat + 1 < 2 ^ 32 ∧
      CarriedBy mode context supplies extra (advanced state) instruction)
    {before : Hash32} (same : before.toBytes = (Machine.running state).commitment.bytes)
    {proof : Proof} (honest : mode.honest → proof.rest = state.shown.bytes ++
      if step = lastStep then [] else
        (state.modules[state.pc.module.toNat]?).elim [] fun module =>
          shownStep state module extra) :
    Gives mode (Right context step supplies (.running state))
      (Reading.step context step before proof) := by
  rw [step_opening]
  refine (gives_opening_running thread within present same honest).bind (fun r proof' h => ?_)
    fun _ => grows_afterwards
  obtain ⟨⟨status, opened⟩, rest⟩ := h
  rw [show afterwards context step r.2 r.1 = Reading.running context step r.2 by rw [status]; rfl]
  by_cases last : step = lastStep
  · have eq : Reading.running context step r.2 =
        pure (stopped "Machine errored:" r.2.globalState).digest := by
      unfold Reading.running
      rw [ite_eq_left last]
    rw [eq]
    refine fun _ => right_stopped (after := .errored state.globalState) given (fun supply => ?_) ?_
    · rw [next_running_eq thread early]
      exact ite_eq_left last
    · exact (Commitment.toBytes_digest (Commitment.length_keccak _)).trans
        (keccak_congr (append_congr rfl opened.shows.globalState))
  · obtain ⟨module, code, instruction, moduleHere, codeHere, next, small, carried⟩ :=
      carried last opened.mainPresent
    have rule : ∀ supply, (Machine.running state).next context.setting step supply =
        state.next context.setting supply := fun supply => by
      rw [next_running_eq thread early]
      exact ite_eq_right last
    have good := wellFormed _ (List.mem_of_getElem? moduleHere)
    have right := gives_running (step := step) last (Nat.lt_of_le_of_lt (Nat.succ_le_succ early)
        (by decide)) within
      (fun honest supply after among h => present' honest supply after among ((rule supply).trans h))
      moduleHere codeHere next
      { memory := Nat.lt_of_le_of_lt (length_le_of_wellFormed good.memory) (by decide)
        modules := fun honest => (indices honest).1.1
        code := fun honest =>
          have fit := (indices honest).1.2 _ (List.mem_of_getElem? moduleHere)
          ⟨fit.functionCount, fit.instructionCount _ (List.mem_of_getElem? codeHere)⟩ }
      small carried opened (proof := proof') (fun honest => by
        rw [rest honest, ite_eq_right last, moduleHere]
        rfl)
    revert right
    unfold Gives
    split
    · exact id
    · rintro right fair
      obtain ⟨supply, among, after, h, same⟩ := right fair
      exact ⟨supply, among, after, (rule supply).trans h, same⟩

end Blanc.Nitro.Check
