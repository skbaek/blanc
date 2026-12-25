import Blanc.Nitro.Check.Right
import Blanc.Nitro.Check.Rules

/-!
# Cothreads

The three instructions that start a cothread, remove one, and go from one thread to another.
-/

namespace Blanc.Nitro.Check

open Jaune

variable {mode : Mode} {context : Context} {supply : Supply} {blobProof : Bytes} {state : Running}
  {module : Module}

/-! ## The hashes of the threads -/

theorem absentHash_digest : absentHash.digest = absent := rfl

theorem zeroHash_digest : zeroHash.digest = 0 := by
  rw [Commitment.digest, zeroHash_bytes, U256.toU256_toBytes]

/-- The strings of the newest cothread are known. -/
theorem newest_within {strings : Bytes → Prop} {hash : Thread → Commitment} {newest : Thread}
    {others : List Thread} (eq : state.cothreads = newest :: others)
    (h : (threadsHash (hash state.main) (state.cothreads.map hash)).Within strings) :
    (hash newest).Within strings := by
  rw [eq] at h
  exact h.content.left.right

theorem below_within {strings : Bytes → Prop} {hash : Thread → Commitment}
    (h : (threadsHash (hash state.main) (state.cothreads.map hash)).Within strings) :
    (stackHash "cothread:" (state.cothreads.map hash).tail).Within strings := h.content.right

/-- The stack markers inspected by one instruction when the main thread runs.
A pop tests only the newest frame hash. The honest proof also opens both stacks below it.
A switch with a zero offset cannot enter a cothread. -/
def Waiting (honest : Prop) (state : Running) (instruction : Instruction) : Prop :=
  state.recovery = none →
    match instruction with
    | .new_cothread => ∀ t ∈ state.cothreads.head?, Present t
    | .pop_cothread =>
        (∀ t ∈ state.cothreads.head?, t.framesHash.bytes ≠ absent.toBytes) ∧
        (honest → ∀ t ∈ state.cothreads.tail.head?, Present t)
    | .switch_thread offset => offset ≠ 0 → ∀ t ∈ state.cothreads.head?, Present t
    | _ => True

/-- Only a running machine before the last step reads a cothread instruction. -/
def WaitingPresent (honest : Prop) (step : Nat) : Machine → Prop
  | .running state => step ≠ lastStep →
      ∀ instruction, state.instruction = some instruction → Waiting honest state instruction
  | _ => True

/-- The place for a thread that does not run is empty only if there is no cothread. -/
theorem Others.Shows.absent_iff {others : Others} {hash : Thread → Commitment}
    (h : others.Shows state hash)
    (thread : state.recovery.isSome → state.cothreads ≠ [])
    (main : state.recovery.isSome → (hash state.main).bytes ≠ absent.toBytes)
    (present : state.recovery = none → ∀ t ∈ state.cothreads.head?, (hash t).bytes ≠ absent.toBytes) :
    others.inactive = absent ↔ state.cothreads = [] := by
  have inactive := h.inactive
  unfold idle at inactive
  cases recovery : state.recovery with
  | none =>
    rw [recovery] at inactive
    cases eq : state.cothreads with
    | nil =>
      rw [eq] at inactive
      exact iff_of_true (toBytes_inj (inactive.trans absentHash_bytes)) rfl
    | cons newest rest =>
      rw [eq] at inactive
      refine iff_of_false (fun none => ?_) (List.cons_ne_nil _ _)
      rw [none] at inactive
      exact present recovery newest (by rw [eq]; rfl) inactive.symm
  | some pc =>
    rw [recovery] at inactive
    refine iff_of_false (fun none => ?_) (thread (by rw [recovery]; rfl))
    rw [none] at inactive
    exact main (by rw [recovery]; rfl) inactive.symm

theorem Standing.values_within (h : Standing mode state) :
    (threadsHash state.main.valuesHash (state.cothreads.map Thread.valuesHash)).Within
      mode.strings := h.threads.left.left.mono mode.own_le

theorem Standing.frames_within (h : Standing mode state) :
    (threadsHash state.main.framesHash (state.cothreads.map Thread.framesHash)).Within
      mode.strings := h.threads.right.mono mode.own_le

theorem View.Shows.no_values_iff {view : View} (h : view.Shows state)
    (present : state.recovery = none → ∀ t ∈ state.cothreads.head?, Present t) :
    view.otherValues.inactive = absent ↔ state.cothreads = [] :=
  h.otherValues.absent_iff h.thread (fun inside => (h.main inside).1)
    fun main t mem => (present main t mem).1

theorem View.Shows.no_frames_iff {view : View} (h : view.Shows state)
    (present : state.recovery = none →
      ∀ t ∈ state.cothreads.head?, t.framesHash.bytes ≠ absent.toBytes) :
    view.otherFrames.inactive = absent ↔ state.cothreads = [] :=
  h.otherFrames.absent_iff h.thread (fun inside => (h.main inside).2) present

/-! ## A new cothread -/

/-- Another cothread is put in front of the others. -/
theorem Others.Shows.pushNew {others : Others} {hash : Thread → Commitment}
    (h : others.Shows state hash) (main : state.recovery = none)
    (none_iff : others.inactive = absent ↔ state.cothreads = []) {fresh : Thread}
    (zero : hash fresh = zeroHash) :
    others.pushNew.Shows { state with cothreads := fresh :: state.cothreads } hash := by
  obtain ⟨inactive, rest⟩ := h
  unfold idle at inactive
  rw [main] at inactive
  refine ⟨?_, ?_⟩
  · unfold idle
    dsimp only
    rw [main]
    exact zeroHash_bytes.symm.trans (congrArg Commitment.bytes zero.symm)
  · unfold Others.pushNew
    dsimp only [List.tail_cons]
    cases eq : state.cothreads with
    | nil =>
      rw [ite_eq_left (none_iff.mpr eq)]
      rw [eq] at rest
      exact rest
    | cons newest older =>
      rw [ite_eq_right (mt none_iff.mp (by rw [eq]; exact List.cons_ne_nil _ _))]
      rw [eq] at inactive rest
      exact (Commitment.toBytes_digest (Commitment.length_keccak _)).trans
        (keccak_congr (append_congr (append_congr rfl inactive) rest))

theorem Carried.new_cothread (standing : Standing mode state)
    (present : Waiting mode.honest state .new_cothread) :
    Carried mode context supply blobProof state module .new_cothread := by
  refine ⟨.new_cothread, rfl, follows_start standing fun shown shows => ?_⟩
  refine .get (fun _ _ h => h.2.1) (.getRule (fun _ _ h => h.2.2) ?_)
  refine .failIf (by rw [shows.recovery]; exact recoveryHash_ne_absent _)
    (fun _ _ h => h.1.stands.view) fun _ inside => .set fun shown' _ h => ?_
  obtain ⟨-, rfl, -⟩ := h
  have main : state.recovery = none := Option.not_isSome_iff_eq_none.mp inside
  have active : ∀ cothreads, Running.active { state with cothreads } = state.active := by
    intro cothreads
    unfold Running.active
    rw [main]
  exact
    { shows with
      thread := fun _ => List.cons_ne_nil _ _
      values := by rw [active]; exact shows.values
      frames := by rw [active]; exact shows.frames
      otherValues := shows.otherValues.pushNew main (shows.no_values_iff present) rfl
      otherFrames := shows.otherFrames.pushNew main
        (shows.no_frames_iff fun main t mem => (present main t mem).2) rfl }

/-! ## Removing a cothread -/

/-- The programs read the hashes for the threads below the newest cothread. -/
theorem yields_popOther {items : List Commitment} {others : Others} {proof : Proof} {left : Bytes}
    (lengths : ∀ item ∈ items, item.bytes.length = 32)
    (present : mode.honest → ∀ item ∈ items.head?, item.bytes ≠ absent.toBytes)
    (within : (stackHash "cothread:" items).Within mode.strings)
    (rest : others.rest.toBytes = (stackHash "cothread:" items).bytes)
    (honest : mode.honest → proof.rest =
      (items.headD absentHash ++ stackHash "cothread:" items.tail).bytes ++ left) :
    Yields mode ⟨(items.headD absentHash).digest, (stackHash "cothread:" items.tail).digest⟩ left
      (Reading.popOther others proof) := by
  have tailLength := length_stackHash "cothread:" items.tail
  by_cases mine : mode.honest
  · have headLength : (items.headD absentHash).bytes.length = 32 := by
      cases items with
      | nil => rfl
      | cons item _ => exact lengths item List.mem_cons_self
    have last : Reads (if (items.headD absentHash).digest = absent then do
          Reading.require ((stackHash "cothread:" items.tail).digest = 0 ∧ others.rest = 0)
          return ⟨(items.headD absentHash).digest, (stackHash "cothread:" items.tail).digest⟩
        else do
          Reading.compare (.keccak ("cothread:" ++ word (items.headD absentHash).digest ++
            word (stackHash "cothread:" items.tail).digest)) others.rest.toBytes
          return ⟨(items.headD absentHash).digest, (stackHash "cothread:" items.tail).digest⟩) []
        (⟨(items.headD absentHash).digest, (stackHash "cothread:" items.tail).digest⟩ : Others) := by
      cases items with
      | nil =>
        rw [ite_eq_left (show (List.headD [] absentHash).digest = absent from rfl)]
        exact (Reads.require ⟨zeroHash_digest, toBytes_inj (rest.trans zeroHash_bytes)⟩).bind
          (text' := []) (.pure _)
      | cons item items =>
        rw [ite_eq_right fun none => present mine item rfl (by
          rw [← none]
          exact (Commitment.toBytes_digest headLength).symm)]
        refine (Reads.compare (.trans (keccak_congr (append_congr (append_congr rfl ?_) ?_))
          rest.symm)).bind (text' := []) (.pure _)
        · exact Commitment.toBytes_digest headLength
        · exact Commitment.toBytes_digest tailLength
    have reads : Reads (Reading.popOther others)
        (items.headD absentHash ++ stackHash "cothread:" items.tail).bytes _ :=
      ((Reads.hash headLength).bind ((Reads.hash tailLength).bind last)).cast
        (by rw [List.append_nil]; rfl)
    obtain ⟨proof', ran, rest⟩ := reads proof left (honest mine)
    rw [ran]
    exact fun _ => ⟨rfl, fun _ => rest⟩
  · cases ran : Reading.popOther others proof with
    | none => exact mine
    | some r =>
      obtain ⟨read, proof'⟩ := r
      intro fair
      refine ⟨?_, fun h => absurd h mine⟩
      obtain ⟨⟨inactive, proof1⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨older, proof2⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      dsimp only at ran
      split at ran
      · rename_i none
        obtain ⟨⟨_, proof3⟩, required, ran⟩ := Option.bind_eq_some_iff.mp ran
        cases ran
        unfold Reading.require at required
        split at required
        · rename_i both
          cases items with
          | nil => rw [none, both.1, List.tail_nil, stackHash, zeroHash_digest]; rfl
          | cons item items =>
            rw [both.2] at rest
            exact absurd rest.symm ((mode.clear mine).ne_zero within
              (.pair (tag := "cothread:") (by decide)))
        · cases required
      · obtain ⟨⟨_, proof3⟩, compared, ran⟩ := Option.bind_eq_some_iff.mp ran
        cases ran
        obtain ⟨equal, among⟩ := compare_eq compared
        have held := fair.within mine among
        cases items with
        | nil =>
          exact absurd ((equal.trans rest).trans zeroHash_bytes)
            ((mode.clear mine).ne_zero held (.pair (tag := "cothread:") (by decide)))
        | cons item items =>
          obtain ⟨front, back⟩ := append_split' ((mode.apart mine).open held within
            (equal.trans rest)) ((length_word _).trans tailLength.symm)
          have front := (append_split front rfl).2
          rw [← digest_word inactive, ← digest_word older]
          exact congr (congrArg Others.mk (congrArg Bytes.toU256 front)) (congrArg Bytes.toU256 back)

/-- The threads that are left are those below the newest cothread. -/
theorem others_popped {hash : Thread → Commitment} (length : ∀ thread, (hash thread).bytes.length = 32)
    (main : state.recovery = none) :
    Others.Shows ⟨((state.cothreads.tail.map hash).headD absentHash).digest,
      (stackHash "cothread:" (state.cothreads.tail.map hash).tail).digest⟩
        { state with cothreads := state.cothreads.tail } hash := by
  refine ⟨(Commitment.toBytes_digest ?_).trans ?_, (Commitment.toBytes_digest
    (length_stackHash _ _)).trans (by rw [← List.map_tail])⟩
  · cases state.cothreads.tail with
    | nil => rfl
    | cons first _ => exact length first
  · unfold idle
    dsimp only
    rw [main]

theorem below_present {hash : Thread → Commitment} {items : List Thread}
    (present : ∀ thread ∈ items.head?, (hash thread).bytes ≠ absent.toBytes) :
    ∀ item ∈ (items.map hash).head?, item.bytes ≠ absent.toBytes := by
  cases items with
  | nil => exact fun _ h => nomatch h
  | cons thread _ =>
    rintro _ ⟨⟩
    exact present _ rfl

theorem Carried.pop_cothread (standing : Standing mode state)
    (present : Waiting mode.honest state .pop_cothread) :
    Carried mode context supply blobProof state module .pop_cothread := by
  refine ⟨.pop_cothread, rfl, follows_start standing fun shown shows => ?_⟩
  refine .get (fun _ _ h => h.2.1) (.getRule (fun _ _ h => h.2.2) ?_)
  refine .failIf (or_congr (by rw [shows.recovery]; exact recoveryHash_ne_absent _)
    (shows.no_frames_iff fun main => (present main).1)) (fun _ _ h => h.1.stands.view) fun _ inside => ?_
  have main : state.recovery = none :=
    Option.not_isSome_iff_eq_none.mp fun some => inside (.inl some)
  have values := below_within standing.values_within
  have frames := below_within standing.frames_within
  rw [← List.map_tail] at values frames
  refine Follows.weaken (before := fun shown' state' => Popped mode state _ 0 shown' state' ∧
    shown'.view = shown.view) ?_ (fun _ _ h => ⟨h.1, congrArg Shown.view h.2.1⟩) fun _ _ _ _ h => h
  refine follows_read (fact := (· = shown.view)) (extra := (shownBelow state.cothreads
    Thread.valuesHash ++ shownBelow state.cothreads Thread.framesHash).bytes)
    (left := (shownBelow state.cothreads Thread.framesHash).bytes) _ (fun proof honest =>
      yields_popOther (length_map_commitment fun _ => length_valuesHash _)
        (fun mine => below_present (hash := Thread.valuesHash) (items := state.cothreads.tail)
          fun t mem => ((present main).2 mine t mem).1) values shows.otherValues.rest fun mine =>
          (honest mine).trans ?_) ?_ fun _ => .bind (.read .popOther) fun _ => .modifyView
  · rw [Commitment.bytes_append, shownBelow, List.map_tail (l := state.cothreads.tail)]
    rfl
  refine follows_read (fact := (· = shown.view)) (left := []) _ (fun proof honest => yields_popOther
    (length_map_commitment fun _ => length_framesHash _)
    (fun mine => below_present (hash := Thread.framesHash) (items := state.cothreads.tail)
      fun t mem => ((present main).2 mine t mem).2) frames shows.otherFrames.rest fun mine =>
        (honest mine).trans ?_) ?_ fun _ => .modifyView
  · rw [List.append_nil, shownBelow, List.map_tail (l := state.cothreads.tail)]
    rfl
  refine .set fun shown' _ h => ?_
  rw [h.2]
  have active : Running.active { state with cothreads := state.cothreads.tail } = state.active := by
    unfold Running.active
    rw [main]
  exact
    { shows with
      thread := fun some => by
        dsimp only at some
        rw [main] at some
        cases some
      values := by rw [active]; exact shows.values
      frames := by rw [active]; exact shows.frames
      otherValues := others_popped (fun _ => length_valuesHash _) main
      otherFrames := others_popped (fun _ => length_framesHash _) main }

/-! ## Going to another thread -/

/-- The main thread goes on, and the view is that of its stacks. -/
theorem View.Shows.at {view : View} (h : view.Shows state) (pc : ProgramCounter) :
    View.Shows { view with pc } { state with pc } :=
  { h with
    pc := rfl
    otherValues := ⟨h.otherValues.inactive, h.otherValues.rest⟩
    otherFrames := ⟨h.otherFrames.inactive, h.otherFrames.rest⟩ }

/-- The newest cothread starts to run, and the main thread waits. -/
theorem View.Shows.entered {view : View} (h : view.Shows state)
    (mainPresent : Present state.main)
    (present : state.recovery = none → ∀ t ∈ state.cothreads.head?, Present t)
    (main : state.recovery = none) (there : state.cothreads ≠ []) (pc : ProgramCounter) :
    ∃ switched, View.switch { view with recovery := pc.number.toU256 } = some switched ∧
      switched.Shows { state with recovery := some pc } := by
  obtain ⟨newest, older, eq⟩ := List.exists_cons_of_ne_nil there
  have values := h.otherValues.inactive
  have frames := h.otherFrames.inactive
  unfold idle at values frames
  rw [main, eq] at values frames
  have active : state.active = state.main := by
    unfold Running.active
    rw [main]
  have now : Running.active { state with recovery := some pc } = newest := by
    unfold Running.active
    rw [eq]
    rfl
  refine ⟨_, ite_eq_right (not_or.mpr ⟨mt (h.no_frames_iff fun main t mem =>
    (present main t mem).2).mp there, mt (h.no_values_iff present).mp there⟩), ?_⟩
  exact
    { thread := fun _ => there
      main := fun _ => mainPresent
      values := by
        rw [now]
        exact ⟨[], newest.values, rfl, rfl, values⟩
      otherValues := ⟨(Commitment.toBytes_digest (Window.length_commitment _)).trans
        (h.values.commitment.trans (by rw [active]; rfl)), h.otherValues.rest⟩
      internal := h.internal
      frames := by
        rw [now]
        exact frames
      otherFrames := ⟨(Commitment.toBytes_digest (Frames.length_commitment _)).trans
        (h.frames.commitment.trans (by rw [active]; rfl)), h.otherFrames.rest⟩
      globalState := h.globalState
      pc := h.pc
      recovery := rfl
      modules := h.modules }

/-- The main thread runs again after a cothread, from the place that the machine is at. -/
theorem View.Shows.left {view : View} (h : view.Shows state) (inside : state.recovery.isSome) :
    ∃ switched, View.switch { view with recovery := absent } = some switched ∧
      switched.Shows { state with recovery := none } := by
  obtain ⟨pc, recovery⟩ := Option.isSome_iff_exists.mp inside
  obtain ⟨switched, same, shows⟩ := h.switched recovery
  have there := shows.at state.pc
  unfold View.switch at same ⊢
  split at same
  · cases same
  · rename_i present
    cases same
    refine ⟨_, ite_eq_right present, ?_⟩
    rw [← h.pc] at there
    dsimp only at there ⊢
    rw [h.pc] at there ⊢
    exact there

/-- The last thing that both do is to change the thread that runs. -/
theorem follows_switch {before : Shown → Running → Prop} {change : View → View} {view : View}
    {new : Running} (named : ∀ shown state, before shown state → shown.view = view)
    (switched : ∃ switched, (change view).switch = some switched ∧ switched.Shows new) :
    Follows mode before (modifyView change >>= fun _ => get >>= fun shown =>
        match shown.view.switch with
        | some view => modifyView fun _ => view
        | none => trap)
      (MonadStateOf.set new : Execution Unit) Done := by
  obtain ⟨switched, same, shows⟩ := switched
  rintro shown state start _ _ ⟨⟩
  cases named _ _ start
  have ran : (modifyView change >>= fun _ => get >>= fun shown =>
        match shown.view.switch with
        | some view => modifyView fun _ => view
        | none => trap : Run Unit).run.run shown =
      (match (change shown.view).switch with
        | some view => modifyView fun _ => view
        | none => trap : Run Unit).run.run { shown with view := change shown.view } := rfl
  rw [ran, same]
  exact fun _ => shows

theorem Carried.switch_thread (standing : Standing mode state) (offset : Index)
    (mainPresent : Present state.main)
    (present : Waiting mode.honest state (.switch_thread offset)) :
    Carried mode context supply blobProof state module (.switch_thread offset) := by
  refine ⟨.switch_thread, rfl, follows_start standing fun shown shows => ?_⟩
  refine .get (fun _ _ h => h.2.1) (.getRule (fun _ _ h => h.2.2) ?_)
  have empty : state.cothreads = [] → shown.view.otherFrames.inactive = absent := by
    intro eq
    exact (shows.no_frames_iff fun _ _ mem => by rw [eq] at mem; cases mem).mpr eq
  have recovery : shown.view.recovery = absent ↔ ¬ state.recovery.isSome = true := by
    rw [shows.recovery, ← recoveryHash_ne_absent, not_not]
  have zero_iff : (Instruction.switch_thread offset).argument.digest = 0 ↔ offset = 0 := by
    have number : (Instruction.switch_thread offset).argument.digest.toNat = offset.toNat :=
      index_digest offset
    constructor
    · intro zero
      rw [zero] at number
      exact BitVec.eq_of_toNat_eq number.symm
    · rintro rfl
      exact zeroHash_digest
  have low_eq : low (Instruction.switch_thread offset).argument.digest = offset := by
    unfold low
    rw [show (Instruction.switch_thread offset).argument.digest.toNat = offset.toNat from
      index_digest offset, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  generalize (Instruction.switch_thread offset).argument.digest = argument at zero_iff low_eq ⊢
  generalize (Instruction.shown state module supply blobProof (.switch_thread offset)).bytes = extra
  have shown_eq : ∀ shown' state', (Popped mode state extra 0 shown' state' ∧ shown' = shown ∧
      state' = state) → shown'.view = shown.view := fun _ _ h => congrArg Shown.view h.2.1
  have trapped : ∀ {run : Unit → Run Unit} {rule : Unit → Execution Unit},
      Follows mode (fun shown' state' => Popped mode state extra 0 shown' state' ∧ shown' = shown ∧
        state' = state) (trap >>= run) (Execution.fail >>= rule) Done :=
    .failBoth fun _ _ h => h.1.stands.view
  dsimp only
  apply Follows.iteRule <;> intro fails
  · apply Follows.iteRun <;> intro some
    · exact trapped
    apply Follows.iteRun <;> intro zero <;> apply Follows.iteRun <;> intro inside
    · exact trapped
    rotate_left
    · exact trapped
    rotate_left
    · have both := fails.resolve_left (mt empty some)
      exact absurd (zero_iff.mp zero) (both.mp (not_not.mp (mt recovery.mpr inside)))
    · have both := fails.resolve_left (mt empty some)
      exact absurd (both.mpr (mt zero_iff.mpr zero)) (recovery.mp (not_not.mp inside))
  have newest : state.recovery = none → ∀ t ∈ state.cothreads.head?, Present t := by
    intro main
    apply present main
    intro zero
    exact fails (.inr (iff_of_false (by rw [main]; decide) (not_not.mpr zero)))
  have none_iff := shows.no_frames_iff fun main t mem => (newest main t mem).2
  apply Follows.iteRun <;> intro some
  · exact absurd (.inl (none_iff.mp some)) fails
  apply Follows.iteRun <;> intro zero <;> apply Follows.iteRun <;> intro inside
  · exact absurd (.inr (iff_of_false (recovery.mp inside) (not_not.mpr (zero_iff.mp zero)))) fails
  · exact .iteRule (fun _ => follows_switch shown_eq
      (shows.left (not_not.mp (mt recovery.mpr inside)))) fun no => absurd (zero_iff.mp zero) no
  · exact absurd (.inr (iff_of_true (not_not.mp (mt recovery.mpr inside)) (mt zero_iff.mpr zero)))
      fails
  · refine .iteRule (fun yes => absurd (zero_iff.mpr yes) zero) fun _ => ?_
    rw [low_eq, shows.pc]
    refine follows_sum fun small => ?_
    obtain ⟨switched, made, entered⟩ := shows.entered mainPresent newest
      (Option.not_isSome_iff_eq_none.mp
        (recovery.mp (not_not.mp inside))) (mt empty some)
      { state.pc with instruction := state.pc.instruction + offset - 1 }
    generalize same : state.pc.instruction + offset = after at made entered ⊢
    rw [show ({ state.pc with instruction := after - 1 } : ProgramCounter) =
      { shown.view.pc with instruction := after - 1 } by rw [shows.pc]] at made
    refine .require (fun _ none => zero (zero_iff.mpr ?_)) fun _ =>
      follows_switch shown_eq ⟨switched, made, entered⟩
    rw [← same] at none
    have number := congrArg BitVec.toNat none
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt small] at number
    exact BitVec.eq_of_toNat_eq (Nat.eq_zero_of_add_eq_zero number).2

end Blanc.Nitro.Check
