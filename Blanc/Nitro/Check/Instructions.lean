import Blanc.Nitro.Check.Leaves
import Blanc.Nitro.Wavm.WellFormed

/-!
# Instructions that need little of the proof

`Carried` is what is proved of every instruction, and `Carried.nop` and those after it prove it for
the constants, `drop`, `select` and the local variables.
-/

namespace Blanc.Nitro.Check

open Jaune

/-- What is known of a machine before it carries out an instruction. -/
structure Standing (mode : Mode) (state : Running) : Prop where
  /-- The thread that runs exists. -/
  thread : state.recovery.isSome → state.cothreads ≠ []
  /-- The memories are not too large. -/
  memory : ∀ module ∈ state.modules, module.memory.WellFormed
  /-- Nor are the tables. -/
  tables : ∀ module ∈ state.modules, ∀ table ∈ module.tables, table.WellFormed
  /-- An honest party can write the height of each tree in one byte. -/
  sizes : mode.honest → state.modules.length ≤ 2 ^ 32 ∧
    ∀ module ∈ state.modules, module.globals.length < 2 ^ 32 ∧ module.tables.length < 2 ^ 32
  locals : mode.honest → ∀ frame ∈ state.active.frames, frame.locals.length < 2 ^ 32
  /-- The strings that the stacks are hashed from are those of the machine. -/
  threads : state.stackHashes.Within mode.own
  /-- And those of everything else. -/
  rest : state.rest.Within mode.own

/-- The programs know the instruction, and follow the rule for it from any view of the machine.
`state` is the machine set to go on with the next instruction. -/
def Carried (mode : Mode) (context : Context) (supply : Supply) (blobProof : Bytes)
    (state : Running) (module : Module) (instruction : Instruction) : Prop :=
  ∃ known, operation instruction.opcode = some known ∧
    Follows mode (Popped mode state (instruction.shown state module supply blobProof).bytes 0)
      (known.run context instruction.argument.digest)
      (instruction.execute context.setting supply) Done

/-- What is needed of an instruction if the supply depends on the proof: whatever the programs
accept is what the rule gives for one of these supplies. `extra` is what an honest proof shows. -/
def CarriedBy (mode : Mode) (context : Context) (supplies : Supply → Prop) (extra : Bytes)
    (state : Running) (instruction : Instruction) : Prop :=
  ∃ known, operation instruction.opcode = some known ∧
    ∀ shown, Popped mode state extra 0 shown state →
      match (known.run context instruction.argument.digest).run.run shown with
      | none => ¬ mode.honest
      | some (answer, shown') => mode.Fair shown'.proof → ∃ supply, supplies supply ∧
          ∃ result after, (instruction.execute context.setting supply).run.run state =
            some (result, after) ∧ Matches Done answer shown' result after

/-- With one supply, for which the rule is defined. -/
theorem Carried.by {mode : Mode} {context : Context} {supply : Supply} {blobProof : Bytes}
    {state after : Running} {module : Module} {instruction : Instruction} {result : Except Halt Unit}
    (h : Carried mode context supply blobProof state module instruction)
    (ran : (instruction.execute context.setting supply).run.run state = some (result, after)) :
    CarriedBy mode context (· = supply) (instruction.shown state module supply blobProof).bytes
      state instruction := by
  obtain ⟨known, opcode, follows⟩ := h
  refine ⟨known, opcode, fun shown start => ?_⟩
  have := follows shown state start result after ran
  split
  · rename_i none
    rwa [none] at this
  · rename_i answer shown' some
    rw [some] at this
    exact fun fair => ⟨supply, rfl, result, after, ran, this fair⟩

theorem number_digest {value : Nat} (small : value < 2 ^ 256) :
    (number 32 value).digest.toNat = value := by
  rw [Commitment.digest, bytes_number, bigEndian_word, U256.toU256_toBytes,
    U256.toNat_toU256_of_lt small]

theorem index_digest (index : Index) : (number 32 index.toNat).digest.toNat = index.toNat :=
  number_digest (Nat.lt_of_lt_of_le index.isLt (by decide))

theorem long_digest (index : BitVec 64) : (number 32 index.toNat).digest.toNat = index.toNat :=
  number_digest (Nat.lt_of_lt_of_le index.isLt (by decide))

variable {mode : Mode} {context : Context} {supply : Supply} {blobProof : Bytes} {state : Running}
  {module : Module} {extra : Bytes} {count : Nat}

theorem Popped.stands_all : ∀ shown now, Popped mode state extra count shown now → Stands shown now :=
  fun _ _ h => h.stands

/-- The strings of the innermost frame are known. -/
theorem Standing.frame {innermost : Frame} {outer : List Frame} (h : Standing mode state)
    (eq : state.active.frames = innermost :: outer) : innermost.commitment.Within mode.own := by
  have := active_within (hash := Thread.framesHash) h.thread h.threads.right
  unfold Thread.framesHash at this
  rw [eq] at this
  exact this.content.left.right

theorem Standing.variables {innermost : Frame} {outer : List Frame} (h : Standing mode state)
    (eq : state.active.frames = innermost :: outer) :
    (variablesRoot innermost.locals).Within mode.strings :=
  (h.frame eq).content.right.left.left.right.mono mode.own_le

/-- Read a local variable that is there. -/
theorem follows_local {α β : Type} {innermost : Frame} {outer : List Frame} {frame : RawFrame}
    {next : RawValue × List Hash32 → Run α} {rule : Execution β}
    {good : α → β → Shown → Running → Prop} {fact : View → Prop} (standing : Standing mode state)
    (eq : state.active.frames = innermost :: outer) (shows : frame.Shows innermost)
    {place : Nat} {index : Index} (same : place = index.toNat) {value : Value}
    (here : innermost.locals[index.toNat]? = some value)
    (written : extra =
      (shownVariable (state.active.frames.head?.elim [] Frame.locals) index.toNat).bytes)
    (rest : Follows mode (fun shown now => Popped mode state [] count shown now ∧ fact shown.view)
      (next (raw value, variablePath innermost.locals place)) rule good)
    (grows : ∀ a, Run.Grows (next a)) :
    Follows mode (fun shown now => Popped mode state extra count shown now ∧ fact shown.view)
      (read (.variable frame.locals place) >>= next) rule good := by
  subst same
  refine follows_read _ (fun proof honest => ?_) rest grows
  refine yields_variable (standing.variables eq) shows.locals here
    (fun mine => standing.locals mine _ (by rw [eq]; exact List.mem_cons_self)) fun mine => ?_
  rw [honest mine, List.append_nil, written, eq]
  rfl

/-! ## Constants -/

/-- A constant below `2 ^ 64` is pushed as it is. -/
theorem follows_const {value : Value} {number : Nat} (content : value.content = number)
    (small : number < 2 ^ 64) :
    Follows mode (Popped mode state extra 0)
      (push ⟨value.type.number.toUInt8, ((Nitro.number 32 number).digest.toNat % 2 ^ 64).toU256⟩)
      (Execution.push value) Done :=
  follows_push_done Popped.stands_all (by
    rw [number_digest (Nat.lt_of_lt_of_le small (by decide)), Nat.mod_eq_of_lt small, ← content]
    rfl)

namespace Carried

theorem nop : Carried mode context supply blobProof state module .nop :=
  ⟨.nop, rfl, .pure fun _ _ h => h.stands.view⟩

theorem unreachable : Carried mode context supply blobProof state module .unreachable :=
  ⟨.unreachable, rfl, .fail fun _ _ h => h.stands.view⟩

theorem i32_const (x : BitVec 32) :
    Carried mode context supply blobProof state module (.i32_const x) :=
  ⟨.const .i32, rfl, follows_const (value := .i32 x) rfl (Nat.lt_of_lt_of_le x.isLt (by decide))⟩

theorem i64_const (x : BitVec 64) :
    Carried mode context supply blobProof state module (.i64_const x) :=
  ⟨.const .i64, rfl, follows_const (value := .i64 x) rfl x.isLt⟩

theorem f32_const (x : BitVec 32) :
    Carried mode context supply blobProof state module (.f32_const x) :=
  ⟨.const .f32, rfl, follows_const (value := .f32 x) rfl (Nat.lt_of_lt_of_le x.isLt (by decide))⟩

theorem f64_const (x : BitVec 64) :
    Carried mode context supply blobProof state module (.f64_const x) :=
  ⟨.const .f64, rfl, follows_const (value := .f64 x) rfl x.isLt⟩

/-! ## Values -/

theorem drop : Carried mode context supply blobProof state module .drop :=
  ⟨.drop, rfl, (follows_pop (by decide)).bind
    (fun _ _ => .pure fun _ _ h => h.2.2.stands.view) fun _ => .pure⟩

theorem select : Carried mode context supply blobProof state module .select := by
  refine ⟨.select, rfl, (follows_popInteger (by decide) .w32).bind (fun condition condition' => ?_)
    fun _ => .bind .pop fun _ => .bind .pop fun _ => .push⟩
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine .bind ((follows_pop (by decide)).weaken (fun _ _ h => h.2.2) fun _ _ _ _ h => h)
    (fun upper upper' => ?_) fun _ => .bind .pop fun _ => .push
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine .bind ((follows_pop (by decide)).weaken (fun _ _ h => h.2.2) fun _ _ _ _ h => h)
    (fun lower lower' => ?_) fun _ => .push
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  exact follows_push_done (fun _ _ h => h.2.2.stands) (by split <;> rfl)

/-! ## Local variables -/

theorem local_get (standing : Standing mode state) (index : Index) :
    Carried mode context supply blobProof state module (.local_get index) := by
  refine ⟨.local_get, rfl, follows_frame fun frame innermost outer shows eq => ?_⟩
  refine .orInvalid fun value here => ?_
  refine ((follows_local (fact := fun _ => True) standing eq shows (index_digest index)
    here rfl ?_ fun _ => .push).weaken
    (fun _ _ h => ⟨h, trivial⟩) fun _ _ _ _ h => h)
  exact follows_push_done (fun _ _ h => h.1.stands) rfl

theorem local_set (standing : Standing mode state) (index : Index) :
    Carried mode context supply blobProof state module (.local_set index) := by
  refine ⟨.local_set, rfl, (follows_pop (by decide)).bind (fun new new' => ?_) fun _ =>
    .bind .frame fun _ => .bind (.read .variableAt) fun _ => .bind .orRefuse fun _ =>
      .bind (.read .folded) fun _ => .modifyView⟩
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine Follows.weaken (follows_thread ?_) (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  dsimp only
  split
  · exact .invalid
  rename_i innermost outer eq
  split
  · exact .invalid
  rename_i small
  have small := Nat.lt_of_not_le small
  refine follows_frame_known eq fun frame shows => ?_
  refine follows_local (fact := fun view => view.frames.top = some frame) standing eq shows
    (index_digest index) (List.getElem?_eq_getElem small) rfl ?_
    fun _ => .bind .orRefuse fun _ => .bind (.read .folded) fun _ => .modifyView
  obtain ⟨root, changed, same⟩ := variableRoot_eq small new'
  rw [← index_digest index] at changed
  refine .orRefuse (fun _ => ne_none changed) fun locals made => ?_
  cases changed.symm.trans made
  refine follows_folded (fact := fun view => view.frames.top = some frame) ?_ fun _ => .modifyView
  refine (follows_setFrames (change := fun frames =>
    { frames with top := some { frame with locals := root } }) (fun shown now h => ⟨h.1, ?_⟩)
    rfl).weaken (fun _ _ h => h) fun _ _ _ _ h => h.view
  have frames := h.1.stands.view.frames
  rw [frames_popped h.1, eq] at frames
  unfold Frames.Shows at frames
  rw [h.2] at frames
  obtain ⟨_, _, both, -, below⟩ := frames
  cases both
  exact ⟨_, outer, rfl, { shows with locals := same }, below⟩

end Carried

end Blanc.Nitro.Check
