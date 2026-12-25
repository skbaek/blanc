import Blanc.NativePilot.Nitro.Proof.Fold
import Blanc.NativePilot.Nitro.Proof.Stack
import Blanc.Nitro.Check.Follow
import Blanc.Nitro.Osp.Calls

/-!
# The native program between two routines

Internal. `Holds` is the relation between the memory of the program and what `Check` works on.
`Runs` says that from a place in the program on it does what is left of a check: `S` is on the stack,
the memory is as `Holds` says, and `rest` is the part of the check that is still to come. A routine
that does `part : Run α` gets a lemma of this form, where `next` is arbitrary:

  `(∀ a shown', part gives a and shown' → Runs … (next a) shown') → Runs … (part >>= next) shown`

The premise says what the program goes on with after success. If `part` refuses, the program is shown
to fail, and nothing is asked of `next`. If `part` throws `Halt.failure`, the program goes to `trap`,
and `Traps` is all there is to use: `Runs.trap` forgets `next`. An instruction that ends the program
goes to `stop` in the same way (`Finishes`).

No lemma speaks of the gas that is left. `allow` is what the rest may cost besides what the counters
of the check pay for (`weight`).
-/

namespace Blanc.NativePilot.Nitro

open Jaune Blanc.Lift Blanc.NativePilot.Compiler
open Blanc.Nitro (Halt bigEndian lastStep Inbox)
open Blanc.Nitro.Check (RawValue RawFrame Window Frames Others View ModuleView Proof Shown Run Checked
  Context Operation)

/-! ## What is left of the check -/

/-- What the check gives once the instruction is done. -/
def finish : Except Halt Unit × Shown → Option Checked := fun (result, shown) => do
  let after ← match result with
    | .ok _ => shown.view.commitment
    | .error .finish => some (Blanc.Nitro.Check.stopped "Machine finished:" shown.view.globalState)
    | .error .failure => shown.view.afterFailure
  let read := shown.proof
  return { after := after.digest, opened := read.opened, sha256 := read.sha256, points := read.points,
           questions := read.questions, taken := read.taken, folds := read.folds, values := read.values }

/-- What the check gives if `rest` of the instruction is still to be done. -/
def after (rest : Run Unit) (shown : Shown) : Option Checked := (rest.run.run shown).bind finish

section

variable {α : Type} {part : Run α} {next : α → Run Unit} {shown shown' : Shown}

theorem after_ok {a : α} (ran : part.run.run shown = some (.ok a, shown')) :
    after (part >>= next) shown = after (next a) shown' := by
  unfold after
  rw [Blanc.Nitro.Check.run_bind_eq, ran]
  rfl

theorem after_error {halt : Halt} (ran : part.run.run shown = some (.error halt, shown')) :
    after (part >>= next) shown = after (throw halt) shown' := by
  unfold after
  rw [Blanc.Nitro.Check.run_bind_eq, ran]
  rfl

theorem after_refuse (ran : part.run.run shown = none) :
    after (part >>= next) shown = none := by
  unfold after
  rw [Blanc.Nitro.Check.run_bind_eq, ran]
  rfl

theorem after_trap : after (Blanc.Nitro.Check.trap >>= next) shown =
    after Blanc.Nitro.Check.trap shown := after_error rfl

end

/-! ## What the evaluation is to give -/

/-- What stays the same in a call. -/
structure Env where
  /-- What is known of the calls that the program makes. -/
  R : CallRule
  W : World
  ctx : CallContext
  context : Context
  /-- What the Bridge is asked. -/
  questions : List (Inbox × BitVec 64)
  /-- Where the proof ends in the input. -/
  stop : Nat
  /-- A bound on the memory at the end. -/
  most : Nat

/-- The questions that the evaluation may ask: those of the check, or any if it refuses. -/
def Env.Answers (E : Env) : Option Checked → Prop
  | some checked => ∀ question ∈ checked.questions, question ∈ E.questions
  | none => ∀ question, question ∈ E.questions

/-- What the evaluation is to end with, and what it is to list. -/
def Env.Meets (E : Env) : Option Checked → End → Trace → Prop
  | some checked, e, H => (∃ size, e = .finished checked.after.toBytes size ∧ size ≤ E.most) ∧
      Blanc.Nitro.Lists H checked
  | none, e, _ => e.Refuses

/-- `acts` lists what has been compared from `known` to `known'`. -/
structure Listed (known known' : Proof) (acts : Trace) : Prop where
  opened : ∀ string ∈ known'.opened, string ∈ known.opened ∨ .hash string ∈ acts
  sha256 : ∀ input ∈ known'.sha256, input ∈ known.sha256 ∨ .call 0x02 input ∈ acts
  points : ∀ input ∈ known'.points, input ∈ known.points ∨ .call 0x0A input ∈ acts

theorem Listed.same {known : Proof} {acts : Trace} : Listed known known acts :=
  ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩

theorem Listed.trans {first second third : Proof} {acts acts' : Trace} (h : Listed first second acts)
    (h' : Listed second third acts') : Listed first third (acts ++ acts') := by
  refine ⟨fun x m => ?_, fun x m => ?_, fun x m => ?_⟩
  · rcases h'.opened x m with m | m
    · exact (h.opened x m).imp_right (List.mem_append_left _)
    · exact .inr (List.mem_append_right _ m)
  · rcases h'.sha256 x m with m | m
    · exact (h.sha256 x m).imp_right (List.mem_append_left _)
    · exact .inr (List.mem_append_right _ m)
  · rcases h'.points x m with m | m
    · exact (h.points x m).imp_right (List.mem_append_left _)
    · exact .inr (List.mem_append_right _ m)

/-- The gas that the counters of the check pay for: the layers of Merkle paths, the bytes read, and
the values shown. -/
def weight (folds taken values : Nat) : Nat := 161 * folds + taken + 1000 * values

/-- `k` is no more than what is allowed: `allow` and what the counters grow by. Nothing is said if
the check refuses or the proof is long. -/
def Allowed (allow k : Nat) (known : Proof) (o : Option Checked) : Prop :=
  ∀ checked, o = some checked → checked.Short →
    k + weight known.folds known.taken known.values ≤
      allow + weight checked.folds checked.taken checked.values

/-- From `f` on the program gives what the check gives, with `S` on the stack and from every memory
of which `holds` is known. `known` has been compared before. -/
def Carries (E : Env) (S : List U256) (f : SFunc) (allow : Nat) (holds : Memory → Prop)
    (known : Proof) (o : Option Checked) : Prop :=
  E.Answers o → ∃ k, 0 < k ∧ Allowed allow k known o ∧ ∀ m rd past, holds m → Listed {rest := []} known past →
    SFunc.Ends E.R trees E.W E.ctx ⟨S, m, rd⟩ f k fun e H => E.Meets o e (past ++ H)

namespace Carries

variable {E : Env} {S S' : List U256} {f f' : SFunc} {allow allow' : Nat} {holds holds' : Memory → Prop}
  {known known' : Proof} {o : Option Checked}

/-- A walk from one place to another. `cost` is paid by `allow` and by what the counters grow. -/
theorem step (cost : Nat) (tail : Carries E S' f' allow' holds' known' o)
    (pays : allow' + cost + weight known.folds known.taken known.values ≤
      allow + weight known'.folds known'.taken known'.values)
    (walk : ∀ {k : Nat} {Q : End → Trace → Prop} {m : Memory} {rd : Bytes}, 0 < k → holds m →
      (∀ m' rd' acts, holds' m' → Listed known known' acts →
        SFunc.Ends E.R trees E.W E.ctx ⟨S', m', rd'⟩ f' k fun e H => Q e (acts ++ H)) →
      SFunc.Ends E.R trees E.W E.ctx ⟨S, m, rd⟩ f (k + cost) Q) :
    Carries E S f allow holds known o := by
  intro answers
  obtain ⟨k, positive, allowed, ends⟩ := tail answers
  refine ⟨k + cost, by omega, fun checked is short => ?_, fun m rd past is listed => ?_⟩
  · have := allowed checked is short
    omega
  · refine walk positive is fun m' rd' acts is' listed' => ?_
    obtain ⟨e, c, H, ev, less, q⟩ := ends m' rd' (past ++ acts) is' (listed.trans listed')
    exact ⟨e, c, H, ev, less, by dsimp only at q ⊢; rw [← List.append_assoc]; exact q⟩

/-- `step` where nothing is read and nothing compared. -/
theorem quiet (cost : Nat) (tail : Carries E S' f' allow' holds' known o)
    (pays : allow' + cost ≤ allow)
    (walk : ∀ {k : Nat} {Q : End → Trace → Prop} {m : Memory} {rd : Bytes}, 0 < k → holds m →
      (∀ m' rd' acts, holds' m' →
        SFunc.Ends E.R trees E.W E.ctx ⟨S', m', rd'⟩ f' k fun e H => Q e (acts ++ H)) →
      SFunc.Ends E.R trees E.W E.ctx ⟨S, m, rd⟩ f (k + cost) Q) :
    Carries E S f allow holds known o :=
  tail.step cost (by omega) fun positive is go =>
    walk positive is fun m' rd' acts is' => go m' rd' acts is' .same

/-- The check refuses, and the program fails. -/
theorem refuse (cost : Nat) (none : o = .none)
    (walk : ∀ {Q : End → Trace → Prop} {m : Memory} {rd : Bytes}, holds m → (∀ H, Q .stuck H) →
      SFunc.Ends E.R trees E.W E.ctx ⟨S, m, rd⟩ f (cost + 1) Q) :
    Carries E S f allow holds known o := by
  subst none
  refine fun _ => ⟨cost + 1, Nat.succ_pos _, fun _ is => ?_, fun _ _ _ is _ =>
    walk is fun _ _ _ same => ?_⟩
  · cases is
  · cases same

theorem more (h : Carries E S f allow holds known o) (le : allow ≤ allow') :
    Carries E S f allow' holds known o := fun answers =>
  let ⟨k, positive, allowed, ends⟩ := h answers
  ⟨k, positive, fun checked is short => (allowed checked is short).trans (Nat.add_le_add_right le _), ends⟩

theorem weaken (h : Carries E S f allow holds known o) (le : ∀ m, holds' m → holds m) :
    Carries E S f allow holds' known o := fun answers =>
  let ⟨k, positive, allowed, ends⟩ := h answers
  ⟨k, positive, allowed, fun m rd past is => ends m rd past (le m is)⟩

end Carries

/-! ## What the memory holds -/

/-- The bottom of the value stack. -/
abbrev valueBase : Nat := 1241

/-- The frame that is shown, from `frame` to `callerBase`. -/
structure FrameAt (m : Memory) (frame : RawFrame) : Prop where
  returnTo : ValueAt m 861 frame.returnTo
  locals : m.wordAt 894 = frame.locals
  callerModule : (m.read 926 4).1 = bigEndian 4 frame.callerModule.toNat
  callerInternals : (m.read 930 4).1 = bigEndian 4 frame.callerInternals.toNat

/-- A stack of values with its base and the word that holds the address of the top one. `free` is the
end of the room that it may use. -/
structure WindowAt (m : Memory) (slot base spare free : Nat) (window : Window) : Prop where
  pointer : m.wordAt slot = Nat.toU256 (top base window.shown.length)
  values : Stacked m base window.below window.shown
  room : top base (window.shown.length + spare) + 33 ≤ free

/-- The machine. `L` bounds the memory, and `spare` more values can be pushed on either stack. -/
structure MachineAt (L spare : Nat) (m : Memory) (view : View) : Prop where
  size : m.size ≤ L
  /-- The machine runs. -/
  status : m.wordAt 540 = 0
  /-- `ibase`, which depends on how many values are shown. -/
  ibase : ∃ base < L, m.wordAt 508 = Nat.toU256 base ∧ WindowAt m 444 valueBase spare base view.values ∧
    WindowAt m 476 base spare L view.internal
  otherValues : m.wordAt 700 = view.otherValues.inactive ∧ m.wordAt 732 = view.otherValues.rest
  otherFrames : m.wordAt 764 = view.otherFrames.inactive ∧ m.wordAt 796 = view.otherFrames.rest
  noFrame : m.wordAt 668 = if view.frames.top.isSome then 0 else 1
  chain : m.wordAt 828 = view.frames.below
  frame : ∀ frame, view.frames.top = some frame → FrameAt m frame
  globalState : m.wordAt 208 = view.globalState
  pc : (m.read 240 12).1 = bigEndian 4 view.pc.module.toNat ++ bigEndian 4 view.pc.function.toNat ++
    bigEndian 4 view.pc.instruction.toNat
  recovery : m.wordAt 252 = view.recovery
  modules : m.wordAt 284 = view.modules

/-- The path of a Merkle tree in the input, at the place `p` of its length. -/
structure PathAt (input : Bytes) (stop p : Nat) (path : List U256) : Prop where
  length : countAt input p = path.length
  words : wordsAt input (p + 1) path.length = path
  inside : p + 1 + 32 * path.length ≤ stop

/-- The module that runs, and in the word `modPath` where its path is in the input. -/
structure ModuleAt (input : Bytes) (stop : Nat) (m : Memory) (module : ModuleView)
    (path : List U256) : Prop where
  globals : m.wordAt 1049 = module.globals
  size : (m.read 969 8).1 = bigEndian 8 module.size.toNat
  maxPages : (m.read 977 8).1 = bigEndian 8 module.maxPages.toNat
  memory : m.wordAt 985 = module.memory
  tables : m.wordAt 1113 = module.tables
  functions : m.wordAt 1145 = module.functions
  extra : m.wordAt 1177 = module.extra
  internals : (m.read 1209 4).1 = bigEndian 4 module.internals.toNat
  path : ∃ p, m.wordAt 636 = Nat.toU256 p ∧ PathAt input stop p path

/-- The rest of the proof in the input. -/
structure RestAt (input : Bytes) (stop : Nat) (rest : Bytes) : Prop where
  inside : rest.length ≤ stop
  bytes : (input.drop (stop - rest.length)).take rest.length = rest

/-- Words that a part of an instruction keeps at fixed places besides the machine and the module. -/
abbrev Words := List (Nat × U256)

/-- The argument of the instruction. -/
abbrev argumentAt (argument : U256) : Nat × U256 := (176, argument)

/-- The place in the input of the rest of the proof. The program does not keep it up when it reads the
proof for the last time. -/
abbrev cursorAt (E : Env) (shown : Shown) : Nat × U256 :=
  (112, Nat.toU256 (E.stop - shown.proof.rest.length))

/-- None of the words is in the part of the memory that holds the values. -/
def Apart (words : Words) : Bool :=
  words.all fun word => (Nat.ble 112 word.1 && Nat.ble (word.1 + 32) 444) ||
    (Nat.ble 508 word.1 && Nat.ble (word.1 + 32) valueBase)

/-- What the memory holds between two routines. -/
structure Holds (E : Env) (L spare : Nat) (words : Words) (shown : Shown) (m : Memory) : Prop where
  machine : MachineAt L spare m shown.view
  module : ModuleAt E.ctx.calldata E.stop m shown.module shown.modulePath
  stopAt : m.wordAt 572 = Nat.toU256 E.stop
  words : ∀ word ∈ words, m.wordAt word.1 = word.2

/-- What is known of the machine and the proof themselves. -/
structure Fair (E : Env) (spare : Nat) (shown : Shown) : Prop where
  values : ∀ value ∈ shown.view.values.shown, value.type.toNat ≤ 6
  internal : ∀ value ∈ shown.view.internal.shown, value.type.toNat ≤ 6
  frame : ∀ frame, shown.view.frames.top = some frame → frame.returnTo.type.toNat ≤ 6
  /-- An instruction pushes no more than four values. -/
  count : shown.view.values.shown.length + shown.view.internal.shown.length + spare ≤
    shown.proof.values + 4
  rest : RestAt E.ctx.calldata E.stop shown.proof.rest

/-! ## The form of the lemmas -/

/-- From `f` on, with `S` on the stack, the program does `rest`, the part of the instruction that is
left, and works out the hash of the machine after it. -/
def Runs (E : Env) (L spare : Nat) (words : Words) (S : List U256) (f : SFunc) (allow : Nat)
    (rest : Run Unit) (shown : Shown) : Prop :=
  Fair E spare shown → Carries E S f allow (Holds E L spare words shown) shown.proof
    (after rest shown)

/-- `commit` hashes the machine and returns the hash. -/
def Commits (E : Env) (L : Nat) : Prop :=
  ∀ {spare words S shown}, S.length + 60 ≤ 1024 →
    Runs E L spare words S Tree.«commit» 6000 (pure ()) shown

/-- `trap` lets the instruction fail. -/
def Traps (E : Env) (L : Nat) : Prop :=
  ∀ {spare words S shown}, S.length + 60 ≤ 1024 →
    Runs E L spare words S Tree.«trap» 7000 Blanc.Nitro.Check.trap shown

/-- `stop` with the status 1 ends the program. `finish` comes there. -/
def Finishes (E : Env) (L : Nat) : Prop :=
  ∀ {spare words S shown}, S.length + 60 ≤ 1024 →
    Runs E L spare words (Nat.toU256 1 :: S) Tree.«stop» 7000 (throw .finish) shown

/-- `dirty` puts the module that is in the memory into the tree of modules, and goes on to
`commit`. -/
def Dirties (E : Env) (L : Nat) : Prop :=
  ∀ {spare words S shown}, S.length + 60 ≤ 1024 →
    Runs E L spare words S Tree.«dirty» 8000 (Blanc.Nitro.Check.setModule shown.module) shown

/-- What is known of the call. -/
structure Fits (E : Env) (L : Nat) : Prop extends Setting E.ctx L where
  /-- The Bridge is an address. `execute` tests it. -/
  bridge : Bytes.toU256 (E.ctx.calldata.sliceD 36 32 0) >>> 160 = 0
  most : L ≤ E.most

/-- `execute` does the operation with this opcode. An opcode is a literal here, so that a walk goes
straight through the choice of the block. The allowance is what an instruction may cost from there on,
besides what the counters pay for and what it costs to copy and hash the content of a preimage or a
message. -/
def Does (E : Env) (L opcode : Nat) (operation : Operation) : Prop :=
  ∀ {argument S shown}, S.length + 100 ≤ 1024 →
    Runs E L 4 [argumentAt argument, cursorAt E shown] (Nat.toU256 opcode :: S) Tree.«execute»
      (65000 + shown.proof.rest.length) (operation.run E.context argument) shown

/-! ## Rules -/

section

variable {E : Env} {L spare : Nat} {words : Words} {S S' : List U256} {f f' : SFunc}
  {allow allow' : Nat} {shown shown' : Shown} {α : Type} {next : α → Run Unit} {rest : Run Unit}

theorem Runs.more (h : Runs E L spare words S f allow rest shown) (le : allow ≤ allow') :
    Runs E L spare words S f allow' rest shown := fun fair => (h fair).more le

/-- Forget some of the words. -/
theorem Runs.forget {words' : Words} (h : Runs E L spare words S f allow rest shown)
    (le : words ⊆ words') : Runs E L spare words' S f allow rest shown := fun fair =>
  (h fair).weaken fun _ is => { is with words := fun word member => is.words word (le member) }

/-- What comes after an instruction fails does not count. -/
theorem Runs.trap (h : Runs E L spare words S f allow Blanc.Nitro.Check.trap shown) :
    Runs E L spare words S f allow (Blanc.Nitro.Check.trap >>= next) shown := fun fair =>
  after_trap (next := next) ▸ h fair

/-- A walk that leaves the memory as it is, up to scratch space. -/
theorem Runs.walk (cost : Nat) (le : cost ≤ allow)
    (tail : Runs E L spare words S' f' (allow - cost) rest shown)
    (walk : ∀ {k : Nat} {Q : End → Trace → Prop} {m : Memory} {rd : Bytes}, 0 < k →
      Holds E L spare words shown m →
      (∀ m' rd' acts, Holds E L spare words shown m' →
        SFunc.Ends E.R trees E.W E.ctx ⟨S', m', rd'⟩ f' k fun e H => Q e (acts ++ H)) →
      SFunc.Ends E.R trees E.W E.ctx ⟨S, m, rd⟩ f (k + cost) Q) :
    Runs E L spare words S f allow rest shown := fun fair =>
  (tail fair).quiet cost (by omega) walk

end

/-! ## The values -/

section

variable {E : Env} {L spare allow : Nat} {words : Words} {S : List U256} {shown : Shown}

/-- The machine with these values and these values on the internal stack. -/
def withStacks (shown : Shown) (values internal : List RawValue) : Shown :=
  { shown with view := { shown.view with
      values := { shown.view.values with shown := values }
      internal := { shown.view.internal with shown := internal } } }

/-- The machine with these values. -/
def withValues (shown : Shown) (values : List RawValue) : Shown :=
  { shown with view := { shown.view with values := { shown.view.values with shown := values } } }

/-- A part of the program that touches scratch space and the two stacks only. -/
theorem Holds.stacks {m m' : Memory} {values internal : List RawValue} {L' spare' : Nat}
    (is : Holds E L spare words shown m) (apart : Apart words = true) (size : m'.size ≤ L')
    (same : ∀ j, 112 ≤ j → j < 444 ∨ 508 ≤ j → j < valueBase → m'.byteAt j = m.byteAt j)
    (windows : ∀ base < L, WindowAt m 444 valueBase spare base shown.view.values →
      WindowAt m 476 base spare L shown.view.internal →
      base < L' ∧ WindowAt m' 444 valueBase spare' base ⟨values, shown.view.values.below⟩ ∧
      WindowAt m' 476 base spare' L' ⟨internal, shown.view.internal.below⟩) :
    Holds E L' spare' words (withStacks shown values internal) m' := by
  have word (i : Nat) (low : 112 ≤ i) (place : i + 32 ≤ 444 ∨ 508 ≤ i ∧ i + 32 ≤ valueBase) :
      m'.wordAt i = m.wordAt i :=
    Memory.wordAt_eq_of_agreeOn fun j _ _ =>
      same j (by omega) (by omega) (by have : valueBase = 1241 := rfl; omega)
  have read (i n : Nat) (low : 112 ≤ i) (place : i + n ≤ 444 ∨ 508 ≤ i ∧ i + n ≤ valueBase) :
      (m'.read i n).1 = (m.read i n).1 :=
    Memory.read_eq_of_agreeOn fun j _ _ =>
      same j (by omega) (by omega) (by have : valueBase = 1241 := rfl; omega)
  obtain ⟨base, less, place, w, w'⟩ := is.machine.ibase
  obtain ⟨less', v, v'⟩ := windows base less w w'
  refine ⟨⟨size, ?_, ⟨base, less', ?_, v, v'⟩, ?_, ?_, ?_, ?_, fun frame top => ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun at_ member => ?_⟩
  · exact (word 540 (by decide) (by decide)).trans is.machine.status
  · exact (word 508 (by decide) (by decide)).trans place
  · exact ⟨(word 700 (by decide) (by decide)).trans is.machine.otherValues.1,
      (word 732 (by decide) (by decide)).trans is.machine.otherValues.2⟩
  · exact ⟨(word 764 (by decide) (by decide)).trans is.machine.otherFrames.1,
      (word 796 (by decide) (by decide)).trans is.machine.otherFrames.2⟩
  · exact (word 668 (by decide) (by decide)).trans is.machine.noFrame
  · exact (word 828 (by decide) (by decide)).trans is.machine.chain
  · have at_ := is.machine.frame frame top
    exact ⟨⟨(same 861 (by decide) (by decide) (by decide)).trans at_.returnTo.1,
      (word 862 (by decide) (by decide)).trans at_.returnTo.2⟩,
      (word 894 (by decide) (by decide)).trans at_.locals,
      (read 926 4 (by decide) (by decide)).trans at_.callerModule,
      (read 930 4 (by decide) (by decide)).trans at_.callerInternals⟩
  · exact (word 208 (by decide) (by decide)).trans is.machine.globalState
  · exact (read 240 12 (by decide) (by decide)).trans is.machine.pc
  · exact (word 252 (by decide) (by decide)).trans is.machine.recovery
  · exact (word 284 (by decide) (by decide)).trans is.machine.modules
  · exact (word 1049 (by decide) (by decide)).trans is.module.globals
  · exact (read 969 8 (by decide) (by decide)).trans is.module.size
  · exact (read 977 8 (by decide) (by decide)).trans is.module.maxPages
  · exact (word 985 (by decide) (by decide)).trans is.module.memory
  · exact (word 1113 (by decide) (by decide)).trans is.module.tables
  · exact (word 1145 (by decide) (by decide)).trans is.module.functions
  · exact (word 1177 (by decide) (by decide)).trans is.module.extra
  · exact (read 1209 4 (by decide) (by decide)).trans is.module.internals
  · obtain ⟨p, at_, path⟩ := is.module.path
    exact ⟨p, (word 636 (by decide) (by decide)).trans at_, path⟩
  · exact (word 572 (by decide) (by decide)).trans is.stopAt
  · have free := List.all_eq_true.mp apart at_ member
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq,
      Nat.ble_eq] at free
    exact (word at_.1 (by omega) (by omega)).trans (is.words at_ member)

theorem WindowAt.keep {m m' : Memory} {slot base free free' spare' : Nat} {window : Window}
    (is : WindowAt m slot base spare free window) (word : m'.wordAt slot = m.wordAt slot)
    (same : ∀ j, base ≤ j → j < free → m'.byteAt j = m.byteAt j) (fewer : spare' ≤ spare)
    (more : free ≤ free') : WindowAt m' slot base spare' free' window := by
  have room := is.room
  unfold top at room
  exact ⟨word.trans is.pointer, is.values.keep fun j low high => same j low (by unfold top at high; omega),
    by unfold top; omega⟩

/-- A part of the program that touches scratch space only keeps all. -/
theorem Holds.above {m m' : Memory} (is : Holds E L spare words shown m) (apart : Apart words = true)
    {n : Nat} (above : Above n L m m') (low : n ≤ 112 := by decide) :
    Holds E L spare words shown m' :=
  is.stacks (values := shown.view.values.shown) (internal := shown.view.internal.shown) apart above.size
    (fun j h _ _ => above.bytes j (Nat.le_trans low h)) fun base less w w' => by
    have := w.room
    unfold valueBase top at this
    exact ⟨less, w.keep (above.wordAt (by omega)) (fun j h _ => above.bytes j (by have : valueBase = 1241 := rfl; omega))
      (Nat.le_refl _) (Nat.le_refl _), w'.keep (above.wordAt (by omega)) (fun j h _ => above.bytes j (by omega))
      (Nat.le_refl _) (Nat.le_refl _)⟩

theorem Fair.popped (fair : Fair E spare shown) {value : RawValue} {rest : List RawValue}
    (is : shown.view.values.shown = value :: rest) : Fair E spare (withValues shown rest) := by
  have count := fair.count
  rw [is, List.length_cons] at count
  exact { fair with
    values := fun value' member => fair.values value' (is ▸ List.mem_cons_of_mem _ member)
    count := by unfold withValues; dsimp only; omega }

theorem Fair.pushed (fair : Fair E (spare + 1) shown) {value : RawValue} (few : value.type.toNat ≤ 6) :
    Fair E spare (withValues shown (value :: shown.view.values.shown)) := by
  have count := fair.count
  exact { fair with
    values := fun value' member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact few
      · exact fair.values value' member
    count := by unfold withValues; dsimp only; rw [List.length_cons]; omega }

theorem Holds.popped {m m' : Memory} (holds : Holds E L spare words shown m)
    (apart : Apart words = true) {value : RawValue} {rest : List RawValue}
    (is : shown.view.values.shown = value :: rest) (size : m'.size ≤ L)
    (same : ∀ j, j < 444 ∨ 476 ≤ j → m'.byteAt j = m.byteAt j)
    (pointer : m'.wordAt 444 = Nat.toU256 (top valueBase rest.length)) :
    Holds E L spare words (withValues shown rest) m' := by
  refine holds.stacks (values := rest) (internal := shown.view.internal.shown) apart size
    (fun j _ _ _ => same j (by omega)) fun base less w w' => ?_
  have room := w.room
  have stack := w.values
  rw [is] at room stack
  unfold top at room
  simp only [List.length_cons] at room
  have : valueBase = 1241 := rfl
  refine ⟨less, ⟨pointer, stack.2.keep fun j _ _ => same j (by omega), by unfold top; dsimp only; omega⟩,
    w'.keep ?_ (fun j _ _ => same j (by omega)) (Nat.le_refl _) (Nat.le_refl _)⟩
  exact Memory.wordAt_eq_of_agreeOn fun j _ _ => same j (by omega)

private theorem pop_none (is : shown.view.values.shown = []) :
    Blanc.Nitro.Check.pop.run.run shown = none := by
  rcases shown with ⟨⟨⟨values, _⟩, _, _, _, _, _, _, _, _⟩, _, _, _⟩
  cases is
  rfl

private theorem pop_some {value : RawValue} {rest : List RawValue}
    (is : shown.view.values.shown = value :: rest) :
    Blanc.Nitro.Check.pop.run.run shown = some (.ok value, withValues shown rest) := by
  rcases shown with ⟨⟨⟨values, _⟩, _, _, _, _, _, _, _, _⟩, _, _, _⟩
  cases is
  rfl

theorem Holds.pushed {m m' : Memory} (holds : Holds E L (spare + 1) words shown m)
    (apart : Apart words = true) {value : RawValue} (size : m'.size ≤ L)
    (same : ∀ j, j < 444 ∨ 476 ≤ j → j < top valueBase (shown.view.values.shown.length + 1) ∨
      top valueBase (shown.view.values.shown.length + 2) ≤ j → m'.byteAt j = m.byteAt j)
    (pointer : m'.wordAt 444 = Nat.toU256 (top valueBase (shown.view.values.shown.length + 1)))
    (at_ : ValueAt m' (top valueBase (shown.view.values.shown.length + 1)) value) :
    Holds E L spare words (withValues shown (value :: shown.view.values.shown)) m' := by
  have : valueBase = 1241 := rfl
  unfold top at same
  refine holds.stacks (values := value :: shown.view.values.shown)
    (internal := shown.view.internal.shown) apart size
    (fun j _ _ _ => same j (by omega) (by omega)) fun base less w w' => ?_
  have room := w.room
  unfold top at room
  refine ⟨less, ⟨pointer, ⟨at_, w.values.keep fun j _ high => same j (by omega) ?_⟩, ?_⟩,
    w'.keep ?_ (fun j _ _ => same j (by omega) (by omega)) (Nat.le_succ _) (Nat.le_refl _)⟩
  · unfold top at high
    omega
  · unfold top
    simp only [List.length_cons]
    omega
  · exact Memory.wordAt_eq_of_agreeOn fun j _ _ => same j (by omega) (by omega)

/-- `pop` takes the top value. -/
theorem pop_runs (set : Setting E.ctx L) {ret : U256} {next : RawValue → Run Unit}
    (small : S.length + 41 ≤ 1024)
    (good : ∀ value rest, shown.view.values.shown = value :: rest →
      Runs E L spare words (ret :: value.type.toU256 :: value.content :: S) Back.«pop.at» (allow - 121)
        (next value) (withValues shown rest))
    (pays : 121 ≤ allow := by omega) (apart : Apart words = true := by rfl) :
    Runs E L spare words (Nat.toU256 444 :: ret :: S) Tree.«pop.from» allow (Blanc.Nitro.Check.pop >>= next)
      shown := by
  intro fair
  have ⟨push0, shifts, clz, mcopy, aligned, below, fixed⟩ := set
  have walk {k m rd Q} (gas : 120 < k) (holds : Holds E L spare words shown m)
      (good : ∀ value rest, shown.view.values.shown = value :: rest → ∀ m',
        Holds E L spare words (withValues shown rest) m' →
        SFunc.Ends E.R trees E.W E.ctx ⟨ret :: value.type.toU256 :: value.content :: S, m', rd⟩
          Back.«pop.at» (k - 120) Q)
      (bad : shown.view.values.shown = [] → ∀ H, Q .stuck H) :
      SFunc.Ends E.R trees E.W E.ctx ⟨Nat.toU256 444 :: ret :: S, m, rd⟩ Tree.«pop.from» k Q := by
    have size := holds.machine.size
    obtain ⟨base, less, -, w, w'⟩ := holds.machine.ibase
    have room := w.room
    unfold top at room
    refine pop_ends set (.inl rfl) (by omega) size (by omega) (b := valueBase) (by decide)
      (by unfold top; omega) w.pointer w.values ?_ ?_
    · intro value rest is _ m' size' grown' frame' pointer
      exact .more (good value rest is m' (holds.popped apart is size'
        frame' pointer)) (by omega)
    · intro no
      refine bad ?_
      cases is : shown.view.values.shown with
      | nil => rfl
      | cons value rest =>
        exact absurd (no value rest is) (Nat.not_lt.mpr (fair.values value (is ▸ List.mem_cons_self)))
  cases is : shown.view.values.shown with
  | nil =>
    refine .refuse 121 (after_refuse ?_) fun {Q m rd} holds stuck => ?_
    · exact pop_none is
    · exact walk (by omega) holds (fun _ _ is' => by cases is.symm.trans is') fun _ => stuck
  | cons value rest =>
    rw [after_ok (pop_some is)]
    refine (good value rest is ?_).quiet 121 (by omega) fun {k Q m rd} positive holds go => ?_
    · exact fair.popped is
    · refine walk (by omega) holds (fun _ _ is' m' holds' => ?_) fun no => by cases is.symm.trans no
      cases is.symm.trans is'
      exact .more (go m' rd [] holds') (by omega)

/-- `pop.int` takes an integer. It goes on at `pop`. -/
theorem popInteger_runs (set : Setting E.ctx L) {ret : U256} (width : Blanc.Nitro.Width)
    {next : BitVec width.bits → Run Unit}
    (small : S.length + 61 ≤ 1024)
    (good : ∀ value rest x, shown.view.values.shown = value :: rest → value.integer width = some x →
      Runs E L spare words (ret :: Nat.toU256 x.toNat :: S) Back.«$ret.pop:10» (allow - 500)
        (next x) (withValues shown rest))
    (pays : 500 ≤ allow := by omega) (apart : Apart words = true := by rfl) :
    Runs E L spare words (Nat.toU256 10 :: Nat.toU256 (wide width) :: ret :: S) Tree.«pop» allow
      (Blanc.Nitro.Check.popInteger width >>= next) shown := by
  intro fair
  have walk {k m rd Q} (gas : 500 < k) (holds : Holds E L spare words shown m)
      (good : ∀ value rest x, shown.view.values.shown = value :: rest → value.integer width = some x →
        ∀ m', Holds E L spare words (withValues shown rest) m' →
        SFunc.Ends E.R trees E.W E.ctx ⟨ret :: Nat.toU256 x.toNat :: S, m', rd⟩
          Back.«$ret.pop:10» (k - 500) Q)
      (bad : (∀ value rest, shown.view.values.shown = value :: rest → value.integer width = none) →
        ∀ H, Q .stuck H) :
      SFunc.Ends E.R trees E.W E.ctx ⟨Nat.toU256 10 :: Nat.toU256 (wide width) :: ret :: S, m, rd⟩ Tree.«pop» k Q := by
    obtain ⟨base, less, -, w, w'⟩ := holds.machine.ibase
    have room := w.room
    unfold top at room
    exact popInt_ends set width (by omega) holds.machine.size (by omega) (b := valueBase) (by decide)
      (by unfold top; omega) w.pointer w.values (fun value rest x is int m' size' grown' same pointer =>
        .more (good value rest x is int m' (holds.popped apart is size' same pointer)) (by omega)) bad
  have refused (no : ∀ value rest, shown.view.values.shown = value :: rest → value.integer width = none) :
      (Blanc.Nitro.Check.popInteger width).run.run shown = none := by
    unfold Blanc.Nitro.Check.popInteger
    rw [Blanc.Nitro.Check.run_bind_eq]
    cases is : shown.view.values.shown with
    | nil => rw [pop_none is]; rfl
    | cons value rest =>
      rw [pop_some is]
      dsimp only [Option.bind]
      rw [no value rest is]
      rfl
  by_cases ok : ∃ value rest x, shown.view.values.shown = value :: rest ∧ value.integer width = some x
  · obtain ⟨value, rest, x, is, int⟩ := ok
    have ran : (Blanc.Nitro.Check.popInteger width).run.run shown =
        some (.ok x, withValues shown rest) := by
      unfold Blanc.Nitro.Check.popInteger
      rw [Blanc.Nitro.Check.run_bind_eq, pop_some is]
      dsimp only [Option.bind]
      rw [int]
      rfl
    rw [after_ok ran]
    refine (good value rest x is int (fair.popped is)).quiet 500 (by omega)
      fun {k Q m rd} positive holds go => ?_
    refine walk (by omega) holds (fun _ _ _ is' int' m' holds' => ?_) fun no => ?_
    · cases is.symm.trans is'
      cases int.symm.trans int'
      exact .more (go m' rd [] holds') (by omega)
    · cases int.symm.trans (no value rest is)
  · have no : ∀ value rest, shown.view.values.shown = value :: rest → value.integer width = none := by
      intro value rest is
      cases int : value.integer width with
      | none => rfl
      | some x => exact absurd ⟨value, rest, x, is, int⟩ ok
    refine .refuse 500 (after_refuse (refused no)) fun {Q m rd} holds stuck => ?_
    exact walk (by omega) holds
      (fun value rest x is int => absurd ⟨value, rest, x, is, int⟩ ok) fun _ => stuck

/-- `append` puts a value on the stack. It goes on to `commit`, or to `dirty` if the module has
changed. -/
theorem append_runs (set : Setting E.ctx L) {value : RawValue} {way : Nat} {next : Unit → Run Unit}
    (small : S.length + 45 ≤ 1024) (few : value.type.toNat ≤ 6) (is : way = 0 ∨ way = 1)
   
    (good : Runs E L spare words S (if way = 0 then Tree.«commit» else Tree.«dirty») (allow - 121) (next ())
      (withValues shown (value :: shown.view.values.shown)))
    (pays : 121 ≤ allow := by omega) (apart : Apart words = true := by rfl) :
    Runs E L (spare + 1) words (Nat.toU256 444 :: Nat.toU256 way :: value.type.toU256 :: value.content :: S)
      Tree.«append» allow (Blanc.Nitro.Check.push value >>= next) shown := by
  intro fair
  have ran : (Blanc.Nitro.Check.push value).run.run shown =
      some (.ok (), withValues shown (value :: shown.view.values.shown)) := rfl
  rw [after_ok ran]
  refine (good (fair.pushed few)).quiet 121 (by omega) fun {k Q m rd} positive holds go => ?_
  have size := holds.machine.size
  obtain ⟨base, less, -, w, w'⟩ := holds.machine.ibase
  have room := w.room
  unfold top at room
  exact append_ends set (.inl rfl) is (by omega) size (by omega) (b := valueBase) (by decide)
    (by unfold top; omega) w.pointer
    fun m' size' _ same pointer at_ => .more (go m' rd [] (holds.pushed apart size' same pointer at_)) (by omega)

end

end Blanc.NativePilot.Nitro
