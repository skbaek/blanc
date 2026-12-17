import Blanc.Lift.Basic
import Jaune.Instructions.WordFacts
import Jaune.Instructions.ShuffleFacts
import Jaune.Instructions.MemoryFacts
import Jaune.Instructions.LogFacts
import Jaune.Instructions.ReadFacts
import Jaune.Instructions.StoreFacts
import Jaune.MessageCall.ResumeFacts
import Jaune.MessageCall.StaticcallEffects

/-!
# Instruction stack transfer for lifted bytecode

The lift checker (`Blanc/Lift/Check.lean`) tracks a frame-relative abstract stack. It does not
restate any opcode's stack effect: it reads one from Jaune's instruction table. Every plain
instruction is a row of one family (`PlainOp.family`), and each family's row says what the step
pops and pushes (`WordRow.arity`/`result`, `ShuffleRow.shuffle`, `MemoryRow.arity`/`effect`,
`LogRow.topics`, `ReadRow.target`/`result`, the two Store rows). `Shape` is that statement as
data, and `Family.run_shape` is its soundness, read off the families' effect laws
(`WordRow.step_ok`, `ShuffleRow.step_ok`, `MemoryRow.step_ok`, `LogRow.step_ok`,
`ReadRow.step_ok`, `SstoreRow.step_ok`, `TstoreRow.step_ok`).

The message operations open a frame and are outside the table (S4). Their stack shape is the
operation's arity with one status word pushed. Jaune states it for all six on every fork
(`NextOp.staticcall_run_effects`, `NextOp.call_run_stack`, `NextOp.callcode_run_stack`,
`NextOp.delegatecall_run_stack`, `NextOp.create_run_stack`, `NextOp.create2_run_stack`), so
`messageStackLaw_all` holds outright for every operation and every `ForkRules`. The premise
`MessageStackLaw rules x` is kept as the interface the lifting theorem states.

No fork is assumed: every law below holds for every `ForkRules`.
-/

namespace Blanc.Lift

open Jaune

/-- A stack effect: pop `n` words and push one word or none, or a shuffle of Jaune's. -/
inductive Shape : Type
  | pops (n : Nat) (push : Bool)
  | shuffle (sh : Shuffle)

/-- A concrete stack change has the shape. -/
def Shape.Holds : Shape → List U256 → List U256 → Prop
  | .pops n push, before, after =>
    ∃ args rest, before = args ++ rest ∧ args.length = n ∧
      (if push then ∃ w, after = w :: rest else after = rest)
  | .shuffle sh, before, after => sh.apply before = some after

/-- Whether a Memory effect pushes a word: `MLOAD` and `KECCAK256`. -/
def memoryPushes : {a : Fin 4} → MemoryEffect a → Bool
  | _, .load => true
  | _, .digest => true
  | _, _ => false

/-- What a Read row pops and pushes, by its target and result. -/
def readShape : (t : ReadTarget) → ReadResult t → Shape
  | .recipient, .push _ => .pops 0 true
  | _, .push _ => .pops 1 true
  | _, .copyCode _ => .pops 4 false

/-- The shape of each family's row. -/
def familyShape : Family → Option Shape
  | .word row => some (.pops row.arity row.result.isSome)
  | .shuffle row => row.shuffle.map .shuffle
  | .memory row => some (.pops row.arity (memoryPushes row.effect))
  | .log row => some (.pops (row.topics.val + 2) false)
  | .read row => some (readShape row.target row.result)
  | .store _ => some (.pops 2 false)

/-- The words a message operation pops. -/
def MessageOp.arity : MessageOp → Nat
  | .create => 3
  | .call => 7
  | .callcode => 7
  | .delegatecall => 6
  | .create2 => 4
  | .staticcall => 6

/-- The shape of a non-jump operation: its family's, or a message operation's arity with the
status word pushed. -/
def nextShape : NextOp → Option Shape
  | .message x => some (.pops (MessageOp.arity x) true)
  | n => (NextOp.family? n).bind familyShape

/-! ### Soundness of the family shapes -/

theorem words_length : ∀ (n : Fin 4) (args : Words n), (Words.toList n args).length = n.val
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem liftMachine_ok {core : Machine → Except (ExceptionalHalt × Machine) Machine}
    {s s' : Frame.State} (h : s.liftMachine core = .ok s') :
    ∃ m, core s.machine = .ok m ∧ s' = s.withMachine m := by
  unfold Frame.State.liftMachine at h
  split at h
  · cases h
  · rename_i m hm
    cases h
    exact ⟨m, hm, rfl⟩

private theorem pops_of {before after args rest : List U256} {n : Nat} {push : Bool}
    (hb : before = args ++ rest) (hl : args.length = n)
    (ha : if push then ∃ w, after = w :: rest else after = rest) :
    (Shape.pops n push).Holds before after :=
  ⟨args, rest, hb, hl, ha⟩

theorem memoryPushes_apply {a : Fin 4} (e : MemoryEffect a) {calldata : Bytes}
    {code : ByteArray} {returnData : Bytes} {args : Words a} {memory memory' : Memory}
    {pushed : Option U256}
    (h : e.apply calldata code returnData args memory = some (memory', pushed)) :
    pushed.isSome = memoryPushes e := by
  revert h
  cases e with
  | copy source =>
    rcases args with ⟨d, o, n⟩
    cases source <;> simp only [MemoryEffect.apply, memoryPushes] <;> intro h
    · cases h; rfl
    · cases h; rfl
    · split at h
      · cases h
      · cases h; rfl
  | move => rcases args with ⟨d, o, n⟩; intro h; simp only [MemoryEffect.apply] at h; cases h; rfl
  | storeWord => rcases args with ⟨i, w⟩; intro h; simp only [MemoryEffect.apply] at h; cases h; rfl
  | storeByte => rcases args with ⟨i, w⟩; intro h; simp only [MemoryEffect.apply] at h; cases h; rfl
  | load => intro h; simp only [MemoryEffect.apply] at h; cases h; rfl
  | digest => rcases args with ⟨i, n⟩; intro h; simp only [MemoryEffect.apply] at h; cases h; rfl

theorem withMachine_stack (s : Frame.State) (m : Machine) :
    (s.withMachine m).stack = m.stack := rfl

/-- **The family shapes are sound.** A successful step of a family whose row has a shape changes
the stack by that shape, on every fork. -/
theorem family_run_shape {f : Family} {sh : Shape} (hsh : familyShape f = some sh)
    {x : Frame.Running} {s' : Frame.State} (h : f.step x = .ok s') :
    sh.Holds x.state.stack s'.stack := by
  cases f with
  | word row =>
    simp only [familyShape, Option.some.injEq] at hsh
    subst hsh
    obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
    obtain ⟨_, args, rest, hs, -, hout, -⟩ := WordRow.step_ok hm
    refine pops_of hs (words_length _ _) ?_
    cases hr : row.result with
    | none => rw [withMachine_stack]; simpa only [Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, hr] using hout
    | some g =>
      simp only [hr, Option.isSome_some, ↓reduceIte]
      exact ⟨_, by rw [withMachine_stack]; simpa only [hr] using hout⟩
  | shuffle row =>
    obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
    obtain ⟨_, _, sh', stack, hrow, happ, -, rfl⟩ := ShuffleRow.step_ok hm
    simp only [familyShape, hrow, Option.map_some, Option.some.injEq] at hsh
    subst hsh
    exact happ
  | memory row =>
    simp only [familyShape, Option.some.injEq] at hsh
    subst hsh
    obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
    obtain ⟨_, args, rest, pushed, hs, -, happ, hout, -⟩ := MemoryRow.step_ok hm
    refine pops_of hs (words_length _ _) ?_
    have hp := memoryPushes_apply row.effect happ
    cases pushed with
    | none =>
      rw [← hp, withMachine_stack]
      simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, MemoryEffect.stackAfter] using
        hout
    | some w =>
      rw [← hp]
      exact ⟨w, by rw [withMachine_stack]; simpa only [MemoryEffect.stackAfter] using hout⟩
  | log row =>
    simp only [familyShape, Option.some.injEq] at hsh
    subst hsh
    simp only [Family.step, Frame.State.liftLog] at h
    split at h
    · cases h
    · rename_i m log hm
      cases h
      obtain ⟨-, offset, size, topics, rest, hs, hlen, -, -, rfl⟩ := LogRow.step_ok hm
      refine pops_of (args := offset :: size :: topics) (by simpa only [List.cons_append] using hs) (by simp only [List.length_cons,
        hlen]) ?_
      simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  | read row =>
    simp only [familyShape, Option.some.injEq] at hsh
    subst hsh
    simp only [Family.step, Frame.State.liftRead] at h
    split at h
    · cases h
    · rename_i m t hm
      cases h
      obtain ⟨-, key, m₁, hp, -, -, -, hdone⟩ := ReadRow.step_ok hm
      have hstack : ((x.state.withMachine m).applyReadTouch x.context.block.rules t).stack =
          m.stack := by
        rw [Frame.State.stack, (Frame.State.applyReadTouch_keeps _ t _).1]; rfl
      rw [hstack]
      rcases row with ⟨av, target, price, result⟩
      cases result with
      | push g =>
        obtain ⟨-, -, rfl⟩ := hdone
        cases target with
        | recipient =>
          cases hp
          exact pops_of (args := []) rfl rfl ⟨_, rfl⟩
        | account =>
          simp only [ReadTarget.pop, Machine.popToAddress] at hp
          split at hp
          · cases hp
          · rename_i w m' hpop
            cases hp
            obtain ⟨rest, hs, rfl⟩ := InstructionStep.pop_eq_ok hpop
            exact pops_of (args := [w]) hs rfl ⟨_, rfl⟩
        | slot =>
          obtain ⟨rest, hs, rfl⟩ := InstructionStep.pop_eq_ok hp
          exact pops_of (args := [key]) hs rfl ⟨_, rfl⟩
        | transient =>
          obtain ⟨rest, hs, rfl⟩ := InstructionStep.pop_eq_ok hp
          exact pops_of (args := [key]) hs rfl ⟨_, rfl⟩
      | copyCode perWord =>
        obtain ⟨d, o, n, rest, hs, -, rfl⟩ := hdone
        simp only [ReadTarget.pop, Machine.popToAddress] at hp
        split at hp
        · cases hp
        · rename_i w m' hpop
          cases hp
          obtain ⟨rest', hs', rfl⟩ := InstructionStep.pop_eq_ok hpop
          refine pops_of (args := [w, d, o, n]) ?_ rfl rfl
          simp only at hs
          simp only [hs', hs, List.cons_append, List.nil_append]
  | store kind =>
    simp only [familyShape, Option.some.injEq] at hsh
    subst hsh
    cases kind with
    | persistent =>
      simp only [Family.step, Frame.State.liftStore] at h
      split at h
      · cases h
      · rename_i m t hm
        cases h
        obtain ⟨key, newVal, rest, -, hs, -, -, hout, -⟩ := SstoreRow.step_ok hm
        refine pops_of (args := [key, newVal]) (by simpa only [List.cons_append,
          List.nil_append] using hs) rfl ?_
        simp only [Bool.false_eq_true, ↓reduceIte, Frame.State.stack,
          Frame.State.applyStoreTouch_machine, Frame.State.withMachine_machine, hout]
    | transient =>
      simp only [Family.step, Frame.State.liftStore] at h
      split at h
      · cases h
      · rename_i m t hm
        cases h
        obtain ⟨key, newVal, rest, -, -, hs, -, rfl, -⟩ := TstoreRow.step_ok hm
        refine pops_of (args := [key, newVal]) (by simpa only [List.cons_append,
          List.nil_append] using hs) rfl ?_
        simp only [Bool.false_eq_true, ↓reduceIte, Frame.State.stack,
          Frame.State.applyStoreTouch_machine, Frame.State.withMachine_machine]

/-! ### Message operations -/

/-- **The stack law of the message operation `x` under the rules `rules`**: a successful run of
`x` in a frame of those rules (in place, or through a child that returned and a resumed caller:
Jaune's `NextOp.Run`), from a stack whose top `MessageOp.arity x` words are `args`, leaves one
status word on the rest. Jaune proves it for `STATICCALL` (`messageStackLaw_staticcall`) and
`CALL` (`messageStackLaw_call`); for the others it is owed by Jaune, and every theorem that
needs it takes it as a premise, for the operations its certificate contains only. Since Jaune
states it for all six (`messageStackLaw_all`), the premise is always dischargeable. -/
def MessageStackLaw (rules : ForkRules) (x : MessageOp) : Prop :=
  ∀ {ctx : CallContext} {s s' : Frame.State} {args rest : List U256},
    ctx.block.rules = rules → s.stack = args ++ rest → args.length = MessageOp.arity x →
    NextOp.Run ctx s (.message x) s' → ∃ w, s'.stack = w :: rest

/-- **`STATICCALL`'s stack law holds on every fork**, from Jaune's
`NextOp.staticcall_run_effects` (ledger row H2). -/
theorem messageStackLaw_staticcall (rules : ForkRules) : MessageStackLaw rules .staticcall := by
  intro ctx s s' args rest _ hs hlen run
  match args, hlen with
  | [g, t, ii, sz, oi, os], _ =>
    exact (NextOp.staticcall_run_effects (gas := g) (target := t) (ii := ii) (size := sz)
      (oi := oi) (os := os) (rest := rest) (by rw [hs]; rfl) run).1

/-- **`CALL`'s stack law holds on every fork**, from Jaune's `NextOp.call_run_stack`. -/
theorem messageStackLaw_call (rules : ForkRules) : MessageStackLaw rules .call := by
  intro ctx s s' args rest _ hs hlen run
  match args, hlen with
  | [g, t, v, ii, sz, oi, os], _ =>
    exact NextOp.call_run_stack (gas := g) (target := t) (value := v) (ii := ii) (size := sz)
      (oi := oi) (os := os) (rest := rest) (by rw [hs]; rfl) run

/-- **`CALLCODE`'s stack law holds on every fork**, from Jaune's `NextOp.callcode_run_stack`. -/
theorem messageStackLaw_callcode (rules : ForkRules) : MessageStackLaw rules .callcode := by
  intro ctx s s' args rest _ hs hlen run
  match args, hlen with
  | [g, t, v, ii, sz, oi, os], _ =>
    exact NextOp.callcode_run_stack (gas := g) (target := t) (value := v) (ii := ii) (size := sz)
      (oi := oi) (os := os) (rest := rest) (by rw [hs]; rfl) run

/-- **`DELEGATECALL`'s stack law holds on every fork**, from Jaune's
`NextOp.delegatecall_run_stack`. -/
theorem messageStackLaw_delegatecall (rules : ForkRules) : MessageStackLaw rules .delegatecall := by
  intro ctx s s' args rest _ hs hlen run
  match args, hlen with
  | [g, t, ii, sz, oi, os], _ =>
    exact NextOp.delegatecall_run_stack (gas := g) (target := t) (ii := ii) (size := sz)
      (oi := oi) (os := os) (rest := rest) (by rw [hs]; rfl) run

/-- **`CREATE`'s stack law holds on every fork**, from Jaune's `NextOp.create_run_stack`. -/
theorem messageStackLaw_create (rules : ForkRules) : MessageStackLaw rules .create := by
  intro ctx s s' args rest _ hs hlen run
  match args, hlen with
  | [e, ii, sz], _ =>
    exact NextOp.create_run_stack (endowment := e) (ii := ii) (size := sz) (rest := rest)
      (by rw [hs]; rfl) run

/-- **`CREATE2`'s stack law holds on every fork**, from Jaune's `NextOp.create2_run_stack`. -/
theorem messageStackLaw_create2 (rules : ForkRules) : MessageStackLaw rules .create2 := by
  intro ctx s s' args rest _ hs hlen run
  match args, hlen with
  | [e, ii, sz, salt], _ =>
    exact NextOp.create2_run_stack (endowment := e) (ii := ii) (size := sz) (salt := salt)
      (rest := rest) (by rw [hs]; rfl) run

/-- **Every message operation's stack law holds on every fork.** -/
theorem messageStackLaw_all (rules : ForkRules) : ∀ x, MessageStackLaw rules x
  | .call => messageStackLaw_call rules
  | .callcode => messageStackLaw_callcode rules
  | .delegatecall => messageStackLaw_delegatecall rules
  | .staticcall => messageStackLaw_staticcall rules
  | .create => messageStackLaw_create rules
  | .create2 => messageStackLaw_create2 rules

/-- The step-level form of the law: an operation that finishes without a frame pops its arity
and pushes one word, and one that opens a frame saves the caller's stack below its arity's
operands as the child's checkpoint. It implies `MessageStackLaw` (`MessageSplitLaw.stackLaw`);
it is the shape the earlier, unindexed premise had, kept as the second route a Jaune unit may
take. -/
def MessageSplitLaw (rules : ForkRules) (x : MessageOp) : Prop :=
  ∀ (ctx : CallContext) (s : Frame.State), ctx.block.rules = rules →
    (∀ s', MessageOp.step ctx s x = .done (.ok s') →
      (Shape.pops (MessageOp.arity x) true).Holds s.stack s'.stack) ∧
    (∀ child pending, MessageOp.step ctx s x = .spawn child pending →
      ∃ args, s.stack = args ++ child.checkpoint.stack ∧ args.length = MessageOp.arity x)

theorem finishTarget_stack (t : ReturnTarget) (r : Frame.Result) (m : Machine) :
    (finishTarget t r m).stack = t.status r :: m.stack := by
  cases t <;> rfl

/-- The resume half, from Jaune's `resume`: a resumed caller has the status word pushed on the
stack it saved. -/
theorem resume_stack {rules : ForkRules} {p : Pending} {saved : Frame.State} {r : Frame.Result}
    {st : Frame.State} (h : resume rules p saved r = .ok (.ok st)) :
    st.stack = p.target.status r :: saved.stack := by
  unfold resume at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  all_goals simp only [Frame.State.stack, finishTarget_stack, absorbMeters_stack]

theorem resumeCaller_stack {rules : ForkRules} {child : Frame} {pending : Pending}
    {result : Except Fault Frame.Result} {state : Frame.State}
    (h : resumeCaller rules child pending result = .ok state) :
    ∃ w, state.stack = w :: child.checkpoint.stack := by
  unfold resumeCaller at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
    · rename_i hres
      cases h
      exact ⟨_, resume_stack hres⟩

private theorem append_inj_left_len {a b c d : List U256} (h : a ++ b = c ++ d)
    (hl : a.length = c.length) : b = d := (List.append_inj h hl).2

/-- The step-level law gives the run-level one. -/
theorem MessageSplitLaw.stackLaw {rules : ForkRules} {x : MessageOp}
    (law : MessageSplitLaw rules x) : MessageStackLaw rules x := by
  intro ctx s s' args rest hr hs hlen run
  obtain ⟨pc, pc', h | ⟨child, p, v, h, -, hres⟩⟩ := run
  · simp only [NextOp.step] at h
    cases ho : MessageOp.step ctx s x with
    | done res =>
      rw [ho] at h
      simp only [MessageOp.Outcome.toStep] at h
      unfold Step.ofHalt at h
      split at h
      · cases h
      · cases h
        obtain ⟨args', rest', hb, hl, w, hw⟩ := (law ctx s hr).1 _ ho
        have : rest = rest' := append_inj_left_len (hs.symm.trans hb) (by rw [hlen, hl])
        exact ⟨w, by rw [hw, this]⟩
    | spawn c p => rw [ho] at h; cases h
  · simp only [NextOp.step] at h
    cases ho : MessageOp.step ctx s x with
    | done res =>
      rw [ho] at h
      simp only [MessageOp.Outcome.toStep] at h
      unfold Step.ofHalt at h
      split at h <;> cases h
    | spawn c q =>
      rw [ho] at h
      simp only [MessageOp.Outcome.toStep, Step.spawn.injEq] at h
      obtain ⟨hc, hq, -⟩ := h
      subst hc hq
      obtain ⟨args', hb, hl⟩ := (law ctx s hr).2 _ _ ho
      have : rest = c.checkpoint.stack :=
        append_inj_left_len (hs.symm.trans hb) (by rw [hlen, hl])
      exact ⟨_, by rw [resume_stack hres, this]⟩

/-! ### Non-jump operations -/

theorem ofHalt_next {pc pc' : Nat} {x : Except (ExceptionalHalt × Frame.State) Frame.State}
    {s' : Frame.State} (h : Step.ofHalt pc x = .next pc' s') : x = .ok s' ∧ pc' = pc := by
  unfold Step.ofHalt at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem ofHalt_ne_spawn {pc pc' : Nat} {x : Except (ExceptionalHalt × Frame.State) Frame.State}
    {child : Frame} {pending : Pending} : Step.ofHalt pc x ≠ .spawn child pending pc' := by
  unfold Step.ofHalt
  split <;> simp only [ne_eq, reduceCtorEq, not_false_eq_true]

/-- A non-message operation runs its family's step. -/
theorem NextOp.step_family {n : NextOp} (hn : ∀ x, n ≠ .message x) (r : Frame.Running) :
    ∃ f, NextOp.family? n = some f ∧ NextOp.step r n = Step.ofHalt (r.pc + n.size) (f.step r) := by
  cases n with
  | plain op => exact ⟨_, rfl, rfl⟩
  | message x => exact absurd rfl (hn x)
  | push xs h => exact ⟨_, rfl, rfl⟩
  | dupn i => exact ⟨_, rfl, rfl⟩
  | swapn i => exact ⟨_, rfl, rfl⟩
  | exchange i => exact ⟨_, rfl, rfl⟩

/-- **Stack transfer of one lifted message step**, given the operation's stack law under the
frame's rules and enough words on the stack. -/
theorem messageRun_shape {ctx : CallContext} {s s' : Frame.State} {x : MessageOp}
    (law : MessageStackLaw ctx.block.rules x) (hlen : MessageOp.arity x ≤ s.stack.length)
    (run : NodeRun ctx s (.message x) s') :
    (Shape.pops (MessageOp.arity x) true).Holds s.stack s'.stack := by
  have hsplit : s.stack = s.stack.take (MessageOp.arity x) ++ s.stack.drop (MessageOp.arity x) :=
    (List.take_append_drop _ _).symm
  obtain ⟨w, hw⟩ := law rfl hsplit (List.length_take_of_le hlen) run.toNextOpRun
  exact ⟨_, _, hsplit, List.length_take_of_le hlen, by simp only [↓reduceIte]; exact ⟨w, hw⟩⟩

/-- **Stack transfer of one lifted non-message step.** A successful step of an operation with a
shape changes the stack by that shape, on every fork. -/
theorem nodeRun_shape {ctx : CallContext} {s s' : Frame.State} {n : NextOp} {sh : Shape}
    (hsh : nextShape n = some sh) (hn : ∀ x, n ≠ .message x)
    (run : NodeRun ctx s n s') : sh.Holds s.stack s'.stack := by
  have hfam : ∀ pc, ∃ f, NextOp.family? n = some f ∧
      NextOp.step ⟨pc, ctx, s⟩ n = Step.ofHalt (pc + n.size) (f.step ⟨pc, ctx, s⟩) :=
    fun pc => NextOp.step_family hn _
  cases run with
  | next pc h =>
    obtain ⟨f, hf, heq⟩ := hfam pc
    rw [heq] at h
    obtain ⟨hrun, -⟩ := ofHalt_next h
    have hsh' : familyShape f = some sh := by
      cases n <;> simp_all only [nextShape, Option.bind_some, ne_eq, not_false_eq_true, implies_true, or_true, exists_false, reduceCtorEq, Option.some.injEq, exists_eq_left', NextOp.message.injEq, forall_eq']
    exact family_run_shape hsh' hrun
  | callDone pc hs =>
    obtain ⟨f, hf, heq⟩ := hfam pc
    rw [heq] at hs; exact absurd hs ofHalt_ne_spawn
  | callRan pc hs =>
    obtain ⟨f, hf, heq⟩ := hfam pc
    rw [heq] at hs; exact absurd hs ofHalt_ne_spawn

/-! ### The producer's operation table -/

/-- The non-jump operations the lift producer (`scripts/lift/lift.py`, its `LEAN_REG` table) may
emit, each with the stack shape the producer assumes for it: the words popped and whether one is
pushed. The producer reads this table and refuses to run unless its own rows are exactly these;
`producerShapes_ok` checks each row against the shape Jaune's instruction table gives
(`nextShape`), so an opcode enters the producer only with the shape its Lean transfer
(`family_run_shape`, `messageRun_shape`) proves. -/
def producerShapes : List (NextOp × Nat × Bool) := [
  (.plain .add, 2, true),  -- ADD (0x01)
  (.plain .mul, 2, true),  -- MUL (0x02)
  (.plain .sub, 2, true),  -- SUB (0x03)
  (.plain .div, 2, true),  -- DIV (0x04)
  (.plain .sdiv, 2, true),  -- SDIV (0x05)
  (.plain .mod, 2, true),  -- MOD (0x06)
  (.plain .smod, 2, true),  -- SMOD (0x07)
  (.plain .addmod, 3, true),  -- ADDMOD (0x08)
  (.plain .mulmod, 3, true),  -- MULMOD (0x09)
  (.plain .exp, 2, true),  -- EXP (0x0a)
  (.plain .signextend, 2, true),  -- SIGNEXTEND (0x0b)
  (.plain .lt, 2, true),  -- LT (0x10)
  (.plain .gt, 2, true),  -- GT (0x11)
  (.plain .slt, 2, true),  -- SLT (0x12)
  (.plain .sgt, 2, true),  -- SGT (0x13)
  (.plain .eq, 2, true),  -- EQ (0x14)
  (.plain .iszero, 1, true),  -- ISZERO (0x15)
  (.plain .and, 2, true),  -- AND (0x16)
  (.plain .or, 2, true),  -- OR (0x17)
  (.plain .xor, 2, true),  -- XOR (0x18)
  (.plain .not, 1, true),  -- NOT (0x19)
  (.plain .byte, 2, true),  -- BYTE (0x1a)
  (.plain .shl, 2, true),  -- SHL (0x1b)
  (.plain .shr, 2, true),  -- SHR (0x1c)
  (.plain .sar, 2, true),  -- SAR (0x1d)
  (.plain .clz, 1, true),  -- CLZ (0x1e)
  (.plain .keccak256, 2, true),  -- KECCAK256 (0x20)
  (.plain .address, 0, true),  -- ADDRESS (0x30)
  (.plain .balance, 1, true),  -- BALANCE (0x31)
  (.plain .origin, 0, true),  -- ORIGIN (0x32)
  (.plain .caller, 0, true),  -- CALLER (0x33)
  (.plain .callvalue, 0, true),  -- CALLVALUE (0x34)
  (.plain .calldataload, 1, true),  -- CALLDATALOAD (0x35)
  (.plain .calldatasize, 0, true),  -- CALLDATASIZE (0x36)
  (.plain .calldatacopy, 3, false),  -- CALLDATACOPY (0x37)
  (.plain .codesize, 0, true),  -- CODESIZE (0x38)
  (.plain .codecopy, 3, false),  -- CODECOPY (0x39)
  (.plain .gasprice, 0, true),  -- GASPRICE (0x3a)
  (.plain .extcodesize, 1, true),  -- EXTCODESIZE (0x3b)
  (.plain .extcodecopy, 4, false),  -- EXTCODECOPY (0x3c)
  (.plain .extcodehash, 1, true),  -- EXTCODEHASH (0x3f)
  (.plain .returndatasize, 0, true),  -- RETURNDATASIZE (0x3d)
  (.plain .returndatacopy, 3, false),  -- RETURNDATACOPY (0x3e)
  (.plain .blockhash, 1, true),  -- BLOCKHASH (0x40)
  (.plain .coinbase, 0, true),  -- COINBASE (0x41)
  (.plain .timestamp, 0, true),  -- TIMESTAMP (0x42)
  (.plain .number, 0, true),  -- NUMBER (0x43)
  (.plain .prevrandao, 0, true),  -- PREVRANDAO (0x44)
  (.plain .gaslimit, 0, true),  -- GASLIMIT (0x45)
  (.plain .chainid, 0, true),  -- CHAINID (0x46)
  (.plain .selfbalance, 0, true),  -- SELFBALANCE (0x47)
  (.plain .basefee, 0, true),  -- BASEFEE (0x48)
  (.plain .blobhash, 1, true),  -- BLOBHASH (0x49)
  (.plain .blobbasefee, 0, true),  -- BLOBBASEFEE (0x4a)
  (.plain .pop, 1, false),  -- POP (0x50)
  (.plain .mload, 1, true),  -- MLOAD (0x51)
  (.plain .mstore, 2, false),  -- MSTORE (0x52)
  (.plain .mstore8, 2, false),  -- MSTORE8 (0x53)
  (.plain .sload, 1, true),  -- SLOAD (0x54)
  (.plain .sstore, 2, false),  -- SSTORE (0x55)
  (.plain .msize, 0, true),  -- MSIZE (0x59)
  (.plain .gas, 0, true),  -- GAS (0x5a)
  (.plain .tload, 1, true),  -- TLOAD (0x5c)
  (.plain .tstore, 2, false),  -- TSTORE (0x5d)
  (.plain .mcopy, 3, false),  -- MCOPY (0x5e)
  (.plain (.log 0), 2, false),  -- LOG0 (0xa0)
  (.plain (.log 1), 3, false),  -- LOG1 (0xa1)
  (.plain (.log 2), 4, false),  -- LOG2 (0xa2)
  (.plain (.log 3), 5, false),  -- LOG3 (0xa3)
  (.plain (.log 4), 6, false),  -- LOG4 (0xa4)
  (.message .create, 3, true),  -- CREATE (0xf0)
  (.message .call, 7, true),  -- CALL (0xf1)
  (.message .callcode, 7, true),  -- CALLCODE (0xf2)
  (.message .staticcall, 6, true),  -- STATICCALL (0xfa)
  (.message .create2, 4, true),  -- CREATE2 (0xf5)
  (.message .delegatecall, 6, true)  -- DELEGATECALL (0xf4)
]

/-- A shape is `.pops k p`. -/
def shapeIsPops (k : Nat) (p : Bool) : Option Shape → Bool
  | some (.pops k' p') => k' == k && p' == p
  | _ => false

/-- **Every producer row has its Lean shape.** -/
theorem producerShapes_ok :
    producerShapes.all (fun r => shapeIsPops r.2.1 r.2.2 (nextShape r.1)) = true := by
  decide +kernel

end Blanc.Lift
