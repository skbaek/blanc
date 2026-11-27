import Blanc.Lift.Basic
import Jaune.Instructions.WordFacts
import Jaune.Instructions.ShuffleFacts
import Jaune.Instructions.MemoryFacts
import Jaune.Instructions.LogFacts
import Jaune.Instructions.ReadFacts
import Jaune.Instructions.StoreFacts
import Jaune.MessageCall.ResumeFacts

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
operation's arity with one status word pushed. The resume half is Jaune's
(`resumeCaller`/`finishTarget` push the status onto the saved caller stack, `absorbMeters_stack`
keeps it); the pop half is not stated by the landed Jaune for `MessageOp.step`, so it is the
named premise `MessageStackLaw` here, owed by Jaune (reported to the master).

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
    {x : Frame.Running} {s' : Frame.State} (h : f.run x = .ok s') :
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
    simp only [Family.run, Frame.State.liftLog] at h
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
    simp only [Family.run, Frame.State.liftRead] at h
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
      simp only [Family.run, Frame.State.liftStore] at h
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
      simp only [Family.run, Frame.State.liftStore] at h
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

/-- The pop half of a message operation's stack shape, which the landed Jaune does not state for
`MessageOp.step`: an operation that finishes without a frame pops its arity and pushes one word,
and one that opens a frame saves the caller's stack below its arity's operands as the child's
checkpoint. Owed by Jaune; every theorem that needs it takes it as a premise, and a certificate
with no message node never needs it. -/
def MessageStackLaw : Prop :=
  ∀ (ctx : CallContext) (s : Frame.State) (x : MessageOp),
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
    ∃ f, NextOp.family? n = some f ∧ NextOp.step r n = Step.ofHalt (r.pc + n.size) (f.run r) := by
  cases n with
  | plain op => exact ⟨_, rfl, rfl⟩
  | message x => exact absurd rfl (hn x)
  | push xs h => exact ⟨_, rfl, rfl⟩
  | dupn i => exact ⟨_, rfl, rfl⟩
  | swapn i => exact ⟨_, rfl, rfl⟩
  | exchange i => exact ⟨_, rfl, rfl⟩

/-- **Stack transfer of one lifted step.** A successful step of an operation with a shape
changes the stack by that shape, on every fork; for a message operation, given
`MessageStackLaw`. -/
theorem nodeRun_shape {ctx : CallContext} {s s' : Frame.State} {n : NextOp} {sh : Shape}
    (hsh : nextShape n = some sh) (law : MessageStackLaw ∨ ∀ x, n ≠ .message x)
    (run : NodeRun ctx s n s') : sh.Holds s.stack s'.stack := by
  by_cases hm : ∃ x, n = .message x
  · obtain ⟨x, rfl⟩ := hm
    have law' : MessageStackLaw := law.resolve_right (fun h => h x rfl)
    simp only [nextShape, Option.some.injEq] at hsh
    subst hsh
    cases run with
    | next pc h =>
      simp only [NextOp.step] at h
      cases ho : MessageOp.step ctx s x with
      | done res =>
        rw [ho] at h
        obtain ⟨rfl, -⟩ := ofHalt_next h
        exact (law' ctx s x).1 s' ho
      | spawn c p => rw [ho] at h; cases h
    | callDone pc hs he hr =>
      simp only [NextOp.step] at hs
      cases ho : MessageOp.step ctx s x with
      | done res => rw [ho] at hs; exact absurd hs ofHalt_ne_spawn
      | spawn c p =>
        rw [ho] at hs
        simp only [MessageOp.Outcome.toStep, Step.spawn.injEq] at hs
        obtain ⟨rfl, rfl, -⟩ := hs
        obtain ⟨args, hargs, hlen⟩ := (law' ctx s x).2 _ _ ho
        obtain ⟨w, hw⟩ := resumeCaller_stack hr
        exact ⟨args, _, hargs, hlen, w, hw⟩
    | callRan pc hs he _ hr =>
      simp only [NextOp.step] at hs
      cases ho : MessageOp.step ctx s x with
      | done res => rw [ho] at hs; exact absurd hs ofHalt_ne_spawn
      | spawn c p =>
        rw [ho] at hs
        simp only [MessageOp.Outcome.toStep, Step.spawn.injEq] at hs
        obtain ⟨rfl, rfl, -⟩ := hs
        obtain ⟨args, hargs, hlen⟩ := (law' ctx s x).2 _ _ ho
        obtain ⟨w, hw⟩ := resumeCaller_stack hr
        exact ⟨args, _, hargs, hlen, w, hw⟩
  · have hn : ∀ x, n ≠ .message x := fun x h => hm ⟨x, h⟩
    have hfam : ∀ pc, ∃ f, NextOp.family? n = some f ∧
        NextOp.step ⟨pc, ctx, s⟩ n = Step.ofHalt (pc + n.size) (f.run ⟨pc, ctx, s⟩) :=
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

end Blanc.Lift
