import Blanc.Nitro.Check.Merkle

/-!
# When a view shows a machine

`View.Shows` says that a view stands for a running machine, whatever part of each stack it shows.
`View.Shows.commitment` is that the programs then hash it to the commitment of the machine, and
`View.shows` is the converse, for hashes without coincidences.
-/

namespace Blanc.Nitro.Check

open Jaune

variable {strings : Bytes → Prop}

theorem keccak_congr {a b : Commitment} (same : a.bytes = b.bytes) :
    a.keccak.bytes = b.keccak.bytes := by
  rw [Commitment.bytes_keccak, Commitment.bytes_keccak, same]

theorem append_congr {a b c d : Commitment} (first : a.bytes = c.bytes) (second : b.bytes = d.bytes) :
    (a ++ b).bytes = (c ++ d).bytes := by
  rw [Commitment.bytes_append, Commitment.bytes_append, first, second]

/-! ## Values -/

theorem pc_number_lt (pc : ProgramCounter) : pc.number < 2 ^ 96 := by
  have := pc.module.isLt
  have := pc.function.isLt
  have := pc.instruction.isLt
  unfold ProgramCounter.number
  omega

theorem content_lt (value : Value) : value.content < 2 ^ 256 := by
  have wide : ∀ {n m : Nat}, n ≤ 256 → m < 2 ^ n → m < 2 ^ 256 := fun h small =>
    Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) h)
  cases value with
  | i32 x => exact wide (by decide) x.isLt
  | i64 x => exact wide (by decide) x.isLt
  | f32 x => exact wide (by decide) x.isLt
  | f64 x => exact wide (by decide) x.isLt
  | refNull => exact Nat.two_pow_pos _
  | funcRef x => exact wide (by decide) x.isLt
  | internalRef pc => exact wide (by decide) (pc_number_lt pc)

theorem raw_content (value : Value) : (raw value).content.toNat = value.content :=
  U256.toNat_toU256_of_lt (content_lt value)

theorem raw_encoding (value : Value) : (raw value).encoding.bytes = value.encoding.bytes :=
  append_congr rfl (bigEndian_word _).symm

theorem raw_commitment (value : Value) : (raw value).commitment.bytes = value.commitment.bytes :=
  keccak_congr (append_congr rfl (raw_encoding value))

theorem RawValue.eq_of_encoding {a b : RawValue} (same : a.encoding.bytes = b.encoding.bytes) :
    a = b := by
  obtain ⟨type, content⟩ := append_split same rfl
  obtain ⟨ta, ca⟩ := a
  obtain ⟨tb, cb⟩ := b
  cases List.singleton_inj.mp type
  cases toBytes_inj content
  rfl

theorem type_number_inj {a b : ValueType} (same : a.number.toUInt8 = b.number.toUInt8) : a = b := by
  cases a <;> cases b <;> first
    | rfl
    | exact absurd same (by decide)

theorem raw_inj {a b : Value} (same : raw a = raw b) : a = b := by
  have content : a.content = b.content := by
    rw [← raw_content a, same, raw_content]
  have type : a.type = b.type := type_number_inj (congrArg RawValue.type same)
  cases a <;> cases b <;> try first
    | cases type; done
    | exact congrArg _ (BitVec.eq_of_toNat_eq content)
    | rfl
  rename_i p q
  obtain ⟨m, f, i⟩ := p
  obtain ⟨m', f', i'⟩ := q
  have := m.isLt; have := f.isLt; have := i.isLt
  have := m'.isLt; have := f'.isLt; have := i'.isLt
  have content : m.toNat * 2 ^ 64 + f.toNat * 2 ^ 32 + i.toNat =
    m'.toNat * 2 ^ 64 + f'.toNat * 2 ^ 32 + i'.toNat := content
  cases BitVec.eq_of_toNat_eq (show m.toNat = m'.toNat by omega)
  cases BitVec.eq_of_toNat_eq (show f.toNat = f'.toNat by omega)
  cases BitVec.eq_of_toNat_eq (show i.toNat = i'.toNat by omega)
  rfl

/-- A shown value with the hash of a value of the machine is this value. -/
theorem raw_of_commitment (apart : NoCollision strings) {shown : RawValue} {value : Value}
    (h : shown.commitment.Within strings) (h' : value.commitment.Within strings)
    (same : shown.commitment.bytes = value.commitment.bytes) : shown = raw value :=
  RawValue.eq_of_encoding
    ((append_split (apart.open h h' same) rfl).2.trans (raw_encoding value).symm)

/-! ## Stacks -/

/-- A window shows a stack: the values shown are the top ones, and the hash is that of the
others. -/
def Window.Shows (window : Window) (values : List Value) : Prop :=
  ∃ top below, values = top ++ below ∧ window.shown = top.map raw ∧
    window.below.toBytes = (valuesHash below).bytes

theorem Window.Shows.commitment {window : Window} {values : List Value} (h : window.Shows values) :
    window.commitment.bytes = (valuesHash values).bytes := by
  obtain ⟨top, below, rfl, shown, rest⟩ := h
  unfold Window.commitment
  rw [shown]
  clear shown
  induction top with
  | nil => exact rest
  | cons value top ih =>
    exact keccak_congr (append_congr (append_congr rfl (raw_commitment value)) ih)

theorem length_valuesHash (values : List Value) : (valuesHash values).bytes.length = 32 := by
  cases values with
  | nil => rfl
  | cons _ _ => exact Commitment.length_keccak _

theorem Window.shows (apart : NoCollision strings) (clear : NoZero strings) {window : Window}
    {values : List Value} (h : window.commitment.Within strings)
    (h' : (valuesHash values).Within strings)
    (same : window.commitment.bytes = (valuesHash values).bytes) : window.Shows values := by
  obtain ⟨shown, below⟩ := window
  induction shown generalizing values with
  | nil => exact ⟨[], values, rfl, rfl, same⟩
  | cons value shown ih =>
    cases values with
    | nil =>
      exact absurd (same.trans zeroHash_bytes)
        (clear.ne_zero h (.pair (tag := "Value stack:") (by decide)))
    | cons first values =>
      obtain ⟨one, two⟩ := append_split (apart.open h h' same)
        (by
          rw [Commitment.bytes_append, Commitment.bytes_append, List.length_append,
            List.length_append]
          exact congrArg (_ + ·) ((Commitment.length_keccak _).trans (Commitment.length_keccak _).symm))
      obtain ⟨top, rest, rfl, shown, below⟩ := ih h'.content.right h.content.right two
      refine ⟨first :: top, rest, rfl, ?_, below⟩
      rw [raw_of_commitment apart h.content.left.right h'.content.left.right
        (append_split one rfl).2]
      exact congrArg (raw first :: ·) shown

/-- A shown frame is this one. -/
structure RawFrame.Shows (shown : RawFrame) (frame : Frame) : Prop where
  returnTo : shown.returnTo = raw frame.returnTo
  locals : shown.locals.toBytes = (variablesRoot frame.locals).bytes
  callerModule : shown.callerModule = frame.callerModule
  callerInternals : shown.callerInternals = frame.callerModuleInternals

theorem RawFrame.Shows.commitment {shown : RawFrame} {frame : Frame} (h : shown.Shows frame) :
    shown.commitment.bytes = frame.commitment.bytes := by
  refine keccak_congr (append_congr rfl (append_congr (append_congr (append_congr ?_ h.locals) ?_) ?_))
  · rw [h.returnTo]
    exact raw_commitment _
  · rw [h.callerModule]
  · rw [h.callerInternals]

theorem number_index_inj {a b : Index} (same : (number 4 a.toNat).bytes = (number 4 b.toNat).bytes) :
    a = b := BitVec.eq_of_toNat_eq (bigEndian_inj a.isLt b.isLt same)

theorem RawFrame.shows (apart : NoCollision strings) {shown : RawFrame} {frame : Frame}
    (h : shown.commitment.Within strings) (h' : frame.commitment.Within strings)
    (same : shown.commitment.bytes = frame.commitment.bytes) : shown.Shows frame := by
  have whole := (append_split (apart.open h h' same) rfl).2
  obtain ⟨whole, internals⟩ := append_split' whole ((length_number _ _).trans (length_number _ _).symm)
  obtain ⟨whole, module⟩ := append_split' whole ((length_number _ _).trans (length_number _ _).symm)
  obtain ⟨returnTo, locals⟩ := append_split whole
    ((Commitment.length_keccak _).trans (Commitment.length_keccak _).symm)
  exact ⟨raw_of_commitment apart h.content.right.left.left.left h'.content.right.left.left.left
    returnTo, locals, number_index_inj module, number_index_inj internals⟩

/-- The commitment to a stack of frames. -/
def framesHash (frames : List Frame) : Commitment :=
  stackHash "Stack frame stack:" (frames.map Frame.commitment)

/-- What is shown of the frames is the innermost one or nothing, and the hash is that of the
others. -/
def Frames.Shows (shown : Frames) (frames : List Frame) : Prop :=
  match shown.top with
  | none => shown.below.toBytes = (framesHash frames).bytes
  | some top => ∃ innermost outer, frames = innermost :: outer ∧ top.Shows innermost ∧
      shown.below.toBytes = (framesHash outer).bytes

theorem Frames.Shows.commitment {shown : Frames} {frames : List Frame} (h : shown.Shows frames) :
    shown.commitment.bytes = (framesHash frames).bytes := by
  obtain ⟨_ | top, below⟩ := shown
  · exact h
  · obtain ⟨innermost, outer, rfl, one, two⟩ := h
    exact keccak_congr (append_congr (append_congr rfl one.commitment) two)

theorem length_framesHash (frames : List Frame) : (framesHash frames).bytes.length = 32 := by
  cases frames with
  | nil => rfl
  | cons _ _ => exact Commitment.length_keccak _

theorem Frames.shows (apart : NoCollision strings) (clear : NoZero strings) {shown : Frames}
    {frames : List Frame} (h : shown.commitment.Within strings)
    (h' : (framesHash frames).Within strings)
    (same : shown.commitment.bytes = (framesHash frames).bytes) : shown.Shows frames := by
  obtain ⟨_ | top, below⟩ := shown
  · exact same
  · cases frames with
    | nil =>
      exact absurd (same.trans zeroHash_bytes)
        (clear.ne_zero h (.pair (tag := "Stack frame stack:") (by decide)))
    | cons innermost outer =>
      obtain ⟨one, two⟩ := append_split' (apart.open h h' same)
        ((length_word _).trans (length_framesHash outer).symm)
      exact ⟨innermost, outer, rfl, RawFrame.shows apart h.content.left.right h'.content.left.right
        (append_split one rfl).2, two⟩

/-! ## Threads -/

/-- What stands for the main thread if a cothread runs, and for the newest cothread otherwise. -/
def idle (state : Running) (hash : Thread → Commitment) : Commitment :=
  match state.recovery with
  | none => (state.cothreads.map hash).headD absentHash
  | some _ => hash state.main

/-- The two hashes are those of the threads that do not run. -/
structure Others.Shows (others : Others) (state : Running) (hash : Thread → Commitment) : Prop where
  inactive : others.inactive.toBytes = (idle state hash).bytes
  rest : others.rest.toBytes = (stackHash "cothread:" (state.cothreads.tail.map hash)).bytes

/-- The hash for all threads, in the terms of the one that runs and the others. -/
theorem threadsHash_eq {state : Running} (thread : state.recovery.isSome → state.cothreads ≠ [])
    (hash : Thread → Commitment) :
    threadsHash (hash state.main) (state.cothreads.map hash) =
      if state.recovery.isSome then
        .keccak ("multistack:" ++ idle state hash ++ hash state.active ++
          stackHash "cothread:" (state.cothreads.tail.map hash))
      else .keccak ("multistack:" ++ hash state.active ++ idle state hash ++
          stackHash "cothread:" (state.cothreads.tail.map hash)) := by
  unfold threadsHash idle Running.active
  cases h : state.recovery with
  | none =>
    rw [List.map_tail]
    rfl
  | some pc =>
    obtain ⟨newest, others, eq⟩ := List.exists_cons_of_ne_nil (thread (by rw [h]; rfl))
    rw [eq]
    rfl

theorem Others.Shows.commitment {others : Others} {state : Running} {hash : Thread → Commitment}
    (thread : state.recovery.isSome → state.cothreads ≠ []) (h : others.Shows state hash)
    {active : Commitment} (runs : active.bytes = (hash state.active).bytes) {whole : Commitment}
    (made : others.commitment active state.recovery.isSome = some whole) :
    whole.bytes = (threadsHash (hash state.main) (state.cothreads.map hash)).bytes := by
  rw [threadsHash_eq thread hash]
  unfold Others.commitment at made
  split at made
  · cases made
  · split at made
    · rename_i inside
      cases made
      rw [ite_eq_left inside]
      exact keccak_congr (append_congr (append_congr (append_congr rfl h.inactive) runs) h.rest)
    · rename_i inside
      cases made
      rw [ite_eq_right inside]
      exact keccak_congr (append_congr (append_congr (append_congr rfl runs) h.inactive) h.rest)

theorem Others.Shows.commitment_isSome {others : Others} {state : Running}
    {hash : Thread → Commitment} (h : others.Shows state hash) {active : Commitment}
    (runs : active.bytes = (hash state.active).bytes)
    (present : ∀ thread, thread = state.active ∨ thread = state.main →
      (hash thread).bytes ≠ absent.toBytes) :
    (others.commitment active state.recovery.isSome).isSome := by
  unfold Others.commitment
  rw [ite_eq_right]
  · split <;> rfl
  · rintro (none | ⟨inside, none⟩)
    · exact present _ (.inl rfl) (runs.symm.trans none)
    · have := h.inactive
      rw [none] at this
      unfold idle at this
      cases h : state.recovery with
      | none => rw [h] at inside; cases inside
      | some _ => rw [h] at this; exact present _ (.inr rfl) this.symm

/-- A successful opening rules out the absent marker for the main thread. When it runs,
the active commitment is checked. When a cothread runs, the inactive word is checked. -/
theorem Others.Shows.main_present {others : Others} {state : Running}
    {hash : Thread → Commitment} (h : others.Shows state hash) {active whole : Commitment}
    (runs : active.bytes = (hash state.active).bytes)
    (made : others.commitment active state.recovery.isSome = some whole) :
    (hash state.main).bytes ≠ absent.toBytes := by
  unfold Others.commitment at made
  split at made
  · cases made
  rename_i present
  intro eq
  apply present
  cases recovery : state.recovery with
  | none =>
    left
    rw [runs, Running.active, recovery]
    exact eq
  | some _ =>
    have same := h.inactive
    rw [idle, recovery] at same
    exact .inr ⟨rfl, toBytes_inj (same.trans eq)⟩

/-- What a hash for all threads fixes. -/
theorem Others.shows (apart : NoCollision strings) {others : Others} {state : Running}
    {hash : Thread → Commitment} (thread : state.recovery.isSome → state.cothreads ≠ [])
    (length : ∀ thread, (hash thread).bytes.length = 32) {active whole : Commitment}
    (made : others.commitment active state.recovery.isSome = some whole)
    (h : whole.Within strings)
    (h' : (threadsHash (hash state.main) (state.cothreads.map hash)).Within strings)
    (length' : active.bytes.length = 32)
    (same : whole.bytes = (threadsHash (hash state.main) (state.cothreads.map hash)).bytes) :
    others.Shows state hash ∧ active.bytes = (hash state.active).bytes ∧ active.Within strings ∧
      (hash state.active).Within strings := by
  have idleLength : (idle state hash).bytes.length = 32 := by
    unfold idle
    split
    · cases state.cothreads with
      | nil => rfl
      | cons first _ => exact length first
    · exact length _
  have restLength : (stackHash "cothread:" (state.cothreads.tail.map hash)).bytes.length = 32 := by
    cases state.cothreads.tail with
    | nil => rfl
    | cons _ _ => exact Commitment.length_keccak _
  rw [threadsHash_eq thread hash] at same h'
  unfold Others.commitment at made
  split at made
  · cases made
  · split at made
    · rename_i inside
      cases made
      rw [ite_eq_left inside] at same h'
      obtain ⟨front, rest⟩ := append_split' (apart.open h h' same)
        ((length_word _).trans restLength.symm)
      obtain ⟨front, runs⟩ := append_split' front (length'.trans (length _).symm)
      exact ⟨⟨(append_split front rfl).2, rest⟩, runs, h.content.left.right, h'.content.left.right⟩
    · rename_i inside
      cases made
      rw [ite_eq_right inside] at same h'
      obtain ⟨front, rest⟩ := append_split' (apart.open h h' same)
        ((length_word _).trans restLength.symm)
      obtain ⟨front, waits⟩ := append_split' front ((length_word _).trans idleLength.symm)
      exact ⟨⟨waits, rest⟩, (append_split front rfl).2, h.content.left.left.right,
        h'.content.left.left.right⟩

/-! ## The machine -/

theorem recovery_ne_absent (pc : ProgramCounter) : pc.number.toU256 ≠ absent := by
  intro same
  have number := congrArg U256.toNat same
  rw [U256.toNat_toU256_of_lt (Nat.lt_of_lt_of_le (pc_number_lt pc) (by decide))] at number
  have big : absent.toNat = 2 ^ 256 - 1 := by decide +kernel
  have := pc_number_lt pc
  omega

/-- The word for the place to go on after a failure. -/
def recoveryHash : Option ProgramCounter → Hash32
  | none => absent
  | some pc => pc.number.toU256

theorem recoveryHash_toBytes (recovery : Option ProgramCounter) :
    (recoveryHash recovery).toBytes = (recoveryWord recovery).bytes := by
  cases recovery with
  | none => exact absentHash_bytes.symm
  | some pc => exact (bigEndian_word _).symm

theorem recoveryHash_ne_absent (recovery : Option ProgramCounter) :
    recoveryHash recovery ≠ absent ↔ recovery.isSome = true := by
  cases recovery with
  | none => exact iff_of_false (fun h => h rfl) Bool.false_ne_true
  | some pc => exact iff_of_true (recovery_ne_absent pc) rfl

/-- Both stack hashes distinguish this thread from the absent marker. -/
def Present (thread : Thread) : Prop :=
  thread.valuesHash.bytes ≠ absent.toBytes ∧ thread.framesHash.bytes ≠ absent.toBytes

/-- The two threads checked when forming the commitment of a running view. -/
def StacksPresent : Machine → Prop
  | .running state => Present state.active ∧ Present state.main
  | _ => True

/-- A view shows a running machine, whatever part of each stack it shows. -/
structure View.Shows (view : View) (state : Running) : Prop where
  /-- The thread that runs exists. -/
  thread : state.recovery.isSome → state.cothreads ≠ []
  /-- The stacks of a main thread that waits do not have the hash that marks an empty place. -/
  main : state.recovery.isSome → state.main.valuesHash.bytes ≠ absent.toBytes ∧
    state.main.framesHash.bytes ≠ absent.toBytes
  values : view.values.Shows state.active.values
  otherValues : view.otherValues.Shows state Thread.valuesHash
  internal : view.internal.Shows state.internalStack
  frames : view.frames.Shows state.active.frames
  otherFrames : view.otherFrames.Shows state Thread.framesHash
  globalState : view.globalState.toBytes = state.globalState.commitment.bytes
  pc : view.pc = state.pc
  recovery : view.recovery = recoveryHash state.recovery
  modules : view.modules.toBytes = (modulesRoot state.modules).bytes

/-- The programs hash a view that shows a machine to the commitment of the machine. -/
theorem View.Shows.commitment {view : View} {state : Running} (h : view.Shows state)
    {whole : Commitment} (made : view.commitment = some whole) :
    whole.bytes = (Machine.running state).commitment.bytes := by
  unfold View.commitment at made
  have inside : decide (view.recovery ≠ absent) = state.recovery.isSome := by
    rw [h.recovery, Bool.eq_iff_iff, decide_eq_true_iff]
    exact recoveryHash_ne_absent _
  rw [inside] at made
  obtain ⟨values, valuesMade, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨frames, framesMade, made⟩ := Option.bind_eq_some_iff.mp made
  cases made
  refine keccak_congr (append_congr (append_congr rfl (append_congr (append_congr ?_ ?_) ?_))
    (append_congr (append_congr (append_congr h.globalState ?_) ?_) h.modules))
  · exact h.otherValues.commitment h.thread h.values.commitment valuesMade
  · exact h.internal.commitment
  · exact h.otherFrames.commitment h.thread h.frames.commitment framesMade
  · rw [h.pc]
  · rw [h.recovery]
    exact recoveryHash_toBytes _

/-- There is a hash, if no stack of a thread has the hash that marks an empty place. -/
theorem View.Shows.commitment_isSome {view : View} {state : Running} (h : view.Shows state)
    (present : ∀ thread, thread = state.active ∨ thread = state.main →
      thread.valuesHash.bytes ≠ absent.toBytes ∧ thread.framesHash.bytes ≠ absent.toBytes) :
    view.commitment.isSome := by
  have inside : decide (view.recovery ≠ absent) = state.recovery.isSome := by
    rw [h.recovery, Bool.eq_iff_iff, decide_eq_true_iff]
    exact recoveryHash_ne_absent _
  obtain ⟨values, valuesMade⟩ := Option.isSome_iff_exists.mp
    (h.otherValues.commitment_isSome h.values.commitment fun t ht => (present t ht).1)
  obtain ⟨frames, framesMade⟩ := Option.isSome_iff_exists.mp
    (h.otherFrames.commitment_isSome h.frames.commitment fun t ht => (present t ht).2)
  unfold View.commitment
  dsimp only
  rw [inside, valuesMade, framesMade]
  rfl

theorem length_threadsHash (main : Commitment) (cothreads : List Commitment) :
    (threadsHash main cothreads).bytes.length = 32 := Commitment.length_keccak _

theorem Others.length_commitment {others : Others} {active whole : Commitment} {inCothread : Bool}
    (made : others.commitment active inCothread = some whole) : whole.bytes.length = 32 := by
  unfold Others.commitment at made
  split at made
  · cases made
  · split at made <;> cases made <;> exact Commitment.length_keccak _

theorem Window.length_commitment (window : Window) : window.commitment.bytes.length = 32 := by
  obtain ⟨_ | ⟨_, _⟩, below⟩ := window
  · exact length_word _
  · exact Commitment.length_keccak _

theorem Frames.length_commitment (frames : Frames) : frames.commitment.bytes.length = 32 := by
  obtain ⟨_ | _, below⟩ := frames
  · exact length_word _
  · exact Commitment.length_keccak _

theorem pc_of_number {a b : ProgramCounter} (same : a.number = b.number) : a = b :=
  Value.internalRef.inj (raw_inj (by
    show RawValue.mk _ a.number.toU256 = RawValue.mk _ b.number.toU256
    rw [same]
    rfl))

theorem zero_ne_absent : zeroHash.bytes ≠ absent.toBytes := by decide +kernel

theorem valuesHash_ne_absent (clear : NoAbsent strings) {values : List Value}
    (h : (valuesHash values).Within strings) : (valuesHash values).bytes ≠ absent.toBytes := by
  cases values with
  | nil => exact zero_ne_absent
  | cons _ _ => exact clear.ne_absent h

theorem framesHash_ne_absent (clear : NoAbsent strings) {frames : List Frame}
    (h : (framesHash frames).Within strings) : (framesHash frames).bytes ≠ absent.toBytes := by
  cases frames with
  | nil => exact zero_ne_absent
  | cons _ _ => exact clear.ne_absent h

theorem main_within {state : Running} {hash : Thread → Commitment}
    (h : (threadsHash (hash state.main) (state.cothreads.map hash)).Within strings) :
    (hash state.main).Within strings := h.content.left.left.right

/-- The strings of a stack of the thread that runs are among those of all threads. -/
theorem active_within {state : Running} {hash : Thread → Commitment}
    (thread : state.recovery.isSome → state.cothreads ≠ [])
    (h : (threadsHash (hash state.main) (state.cothreads.map hash)).Within strings) :
    (hash state.active).Within strings := by
  rw [threadsHash_eq thread hash] at h
  split at h
  · exact h.content.left.right
  · exact h.content.left.left.right

/-- A view with the commitment of a machine shows the machine. -/
theorem View.shows (apart : NoCollision strings) (clear : NoZero strings) {view : View}
    {state : Running} (thread : state.recovery.isSome → state.cothreads ≠ []) {whole : Commitment}
    (made : view.commitment = some whole) (h : whole.Within strings)
    (h' : (Machine.running state).commitment.Within strings)
    (same : whole.bytes = (Machine.running state).commitment.bytes) :
    view.Shows state ∧ Present state.main := by
  unfold View.commitment at made
  obtain ⟨values, valuesMade, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨frames, framesMade, made⟩ := Option.bind_eq_some_iff.mp made
  cases made
  have equal := apart.open h h' same
  have stackLength : ((values ++ view.internal.commitment ++ frames : Commitment)).bytes.length =
      state.stackHashes.bytes.length := by
    unfold Running.stackHashes
    simp only [Commitment.bytes_append, List.length_append, Others.length_commitment valuesMade,
      Others.length_commitment framesMade, Window.length_commitment, length_threadsHash,
      length_valuesHash]
  obtain ⟨front, rest⟩ := append_split equal ((Commitment.length_append _ _).trans
    ((congrArg (_ + ·) stackLength).trans (Commitment.length_append _ _).symm))
  obtain ⟨_, front⟩ := append_split front rfl
  obtain ⟨front, framesSame⟩ := append_split' front
    ((Others.length_commitment framesMade).trans (length_threadsHash _ _).symm)
  obtain ⟨valuesSame, internalSame⟩ := append_split front
    ((Others.length_commitment valuesMade).trans (length_threadsHash _ _).symm)
  have rootLength : (word view.modules).bytes.length = (modulesRoot state.modules).bytes.length := by
    have := congrArg List.length rest
    unfold Running.rest at this
    simp only [Commitment.bytes_append, List.length_append, length_word, length_number] at this
    have recovery : (recoveryWord state.recovery).bytes.length = 32 := by
      rw [← recoveryHash_toBytes]
      exact U256.length_toBytes _
    have global : state.globalState.commitment.bytes.length = 32 := Commitment.length_keccak _
    rw [recovery, global] at this
    rw [length_word]
    omega
  obtain ⟨rest, modules⟩ := append_split' rest rootLength
  obtain ⟨rest, recovery⟩ := append_split' rest (by
    rw [← recoveryHash_toBytes]
    exact (length_word _).trans (U256.length_toBytes _).symm)
  obtain ⟨globalState, pc⟩ := append_split rest
    ((length_word _).trans (Commitment.length_keccak _).symm)
  have recovery : view.recovery = recoveryHash state.recovery :=
    toBytes_inj (recovery.trans (recoveryHash_toBytes _).symm)
  have inside : decide (view.recovery ≠ absent) = state.recovery.isSome := by
    rw [recovery, Bool.eq_iff_iff, decide_eq_true_iff]
    exact recoveryHash_ne_absent _
  rw [inside] at valuesMade framesMade
  have within := h.content.left.right
  have within' := h'.content.left.right
  obtain ⟨otherValues, runs, shown, held⟩ := Others.shows apart (hash := Thread.valuesHash) thread
    (fun _ => length_valuesHash _) valuesMade within.left.left within'.left.left
    (Window.length_commitment _) valuesSame
  obtain ⟨otherFrames, runs', shown', held'⟩ := Others.shows apart (hash := Thread.framesHash) thread
    (fun _ => length_framesHash _) framesMade within.right within'.right
    (Frames.length_commitment _) framesSame
  have main : Present state.main :=
    ⟨otherValues.main_present runs valuesMade, otherFrames.main_present runs' framesMade⟩
  refine ⟨?_, main⟩
  exact
    { thread
      main := fun _ => main
      values := Window.shows apart clear shown held runs
      otherValues
      internal := Window.shows apart clear within.left.right within'.left.right internalSame
      frames := Frames.shows apart clear shown' held' runs'
      otherFrames
      globalState
      pc := pc_of_number (bigEndian_inj (Nat.lt_of_lt_of_le (pc_number_lt _) (by decide))
        (Nat.lt_of_lt_of_le (pc_number_lt _) (by decide)) pc)
      recovery
      modules }

/-! ## The module -/

/-- A view shows a module. -/
structure ModuleView.Shows (view : ModuleView) (module : Module) : Prop where
  globals : view.globals.toBytes = (variablesRoot module.globals).bytes
  size : view.size.toNat = module.memory.content.length
  maxPages : view.maxPages = module.memory.maxPages
  memory : view.memory.toBytes =
    (merkleNode "Memory merkle tree:" module.memory.leafCommitment memoryHeight 0).bytes
  tables : view.tables.toBytes =
    (merkleRoot "Table merkle tree:" (module.tables.map Table.commitment)).bytes
  functions : view.functions.toBytes =
    (merkleRoot "Function merkle tree:" (module.functions.map Function.commitment)).bytes
  extra : view.extra = module.extraHash
  internals : view.internals = module.internalsOffset

theorem ModuleView.Shows.commitment {view : ModuleView} {module : Module} (h : view.Shows module) :
    view.commitment.bytes = module.commitment.bytes := by
  refine keccak_congr (append_congr rfl (append_congr (append_congr (append_congr (append_congr
    (append_congr h.globals (keccak_congr (append_congr rfl (append_congr (append_congr ?_ ?_)
      h.memory)))) h.tables) h.functions) ?_) ?_))
  · rw [h.size]
  · rw [h.maxPages]
  · rw [h.extra]
  · rw [h.internals]

theorem length_merkleRoot {tag : String} {leaves : List Commitment}
    (lengths : ∀ leaf ∈ leaves, leaf.bytes.length = 32) : (merkleRoot tag leaves).bytes.length = 32 :=
  length_merkleNode (length_leafAt lengths) _ _

theorem length_map_commitment {α : Type} {items : List α} {hash : α → Commitment} {size : Nat}
    (length : ∀ item, (hash item).bytes.length = size) :
    ∀ leaf ∈ items.map hash, leaf.bytes.length = size := by
  intro leaf h
  obtain ⟨item, -, rfl⟩ := List.mem_map.mp h
  exact length item

/-- A module view with the commitment of a module shows the module. The size of the memory must
fit in 64 bits, since only these are hashed. -/
theorem ModuleView.shows (apart : NoCollision strings) {view : ModuleView} {module : Module}
    (size : module.memory.content.length < 2 ^ 64) (h : view.commitment.Within strings)
    (h' : module.commitment.Within strings)
    (same : view.commitment.bytes = module.commitment.bytes) : view.Shows module := by
  have hash : ∀ (a : Hash32) {b : Commitment}, b.bytes.length = 32 →
      (word a).bytes.length = b.bytes.length := fun _ _ length => (length_word _).trans length.symm
  have whole := (append_split (apart.open h h' same) rfl).2
  obtain ⟨whole, internals⟩ := append_split' whole ((length_number _ _).trans (length_number _ _).symm)
  obtain ⟨whole, extra⟩ := append_split' whole ((length_word _).trans (length_word _).symm)
  obtain ⟨whole, functions⟩ := append_split' whole
    (hash _ (length_merkleRoot (length_map_commitment fun _ => Commitment.length_keccak _)))
  obtain ⟨whole, tables⟩ := append_split' whole
    (hash _ (length_merkleRoot (length_map_commitment fun _ => Commitment.length_keccak _)))
  obtain ⟨globals, memory⟩ := append_split' whole
    ((Commitment.length_keccak _).trans (Commitment.length_keccak _).symm)
  have memory := (append_split (apart.open h.content.right.left.left.left.left.right
    h'.content.right.left.left.left.left.right memory) rfl).2
  obtain ⟨memory, root⟩ := append_split memory (by
    simp only [Commitment.bytes_append, List.length_append, length_number])
  obtain ⟨sizeSame, pages⟩ := append_split memory ((length_number _ _).trans (length_number _ _).symm)
  exact
    { globals
      size := bigEndian_inj view.size.isLt size sizeSame
      maxPages := BitVec.eq_of_toNat_eq
        (bigEndian_inj view.maxPages.isLt module.memory.maxPages.isLt pages)
      memory := root
      tables
      functions
      extra := toBytes_inj extra
      internals := number_index_inj internals }

end Blanc.Nitro.Check
