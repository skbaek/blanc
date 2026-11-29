import Jaune.FrameRun.Adequacy
import Jaune.MessageCall.DriverInvariants
import Jaune.MessageCall.FrameRelations

/-!
# Synthetic programs for lifted bytecode

This module family relates arbitrary deployed bytes to a structured program through a checked
certificate (`Blanc/Lift/Check.lean`) and one generic theorem (`Blanc/Lift/Sound.lean`). It is
stated over the landed Jaune's frame vocabulary: a frame runs with a fixed `CallContext` (its
code, recipient and message) through `Frame.State`s, and its instructions are Jaune's `NextOp`,
`JumpOp` and `HaltOp`.

Every node except `callNext`'s continuation corresponds to exactly one instruction of the bytes:

* `next n f` — the non-jump instruction `n`, then `f`;
* `last l` — the halting instruction `l`;
* `dest f` — a `JUMPDEST`, then `f`;
* `branch f g` — a `JUMPI`: it pops the destination and the condition, falls through to `f` on
  zero and continues with `g` (the tree at the destination) otherwise;
* `branchTo f k` — a `JUMPI` whose destination is entry `k`, entered as a goto; it falls through
  to `f` on zero;
* `jump k` — a `JUMP` to entry `k`, as a goto within the current frame;
* `callNext k f` — a `JUMP` to entry `k` that runs it as a callee; if the callee returns,
  execution continues with `f` (the tree at the return tag);
* `ret` — a `JUMP` through a return tag: returns to the innermost pending `callNext`;
* `pcAt p f` — a `PC` instruction at program counter `p`, then `f`;
* `undefined` — a byte Jaune cannot decode: reaching it never succeeds.

Return addresses stay on the stack: every jump rule pops exactly the words the instruction pops,
whatever their values. The relation is the safety relation over the frame's own steps, with gas
weakened to `(· ≥ ·)` (`Burn`, `PopBurn`: Jaune's `Frame.State.Related` with that one field
relation, ledger row A6). A nonterminal step is Jaune's `NextOp.Run`; `NodeRun`, the three
continuing constructors of `Frame.Run` read for one instruction, says the same
(`NodeRun.iff_nextOpRun`) and is what the recursion builds.
-/

namespace Blanc.Lift

open Jaune

inductive SFunc : Type
  | branch : SFunc → SFunc → SFunc
  | branchTo : SFunc → Nat → SFunc
  | last : HaltOp → SFunc
  | next : NextOp → SFunc → SFunc
  | dest : SFunc → SFunc
  | jump : Nat → SFunc
  | callNext : Nat → SFunc → SFunc
  | ret : SFunc
  | pcAt : Nat → SFunc → SFunc
  | undefined : SFunc

/-- How a synthetic run ends: the frame stopped with Jaune's exit, or the current callee returned
to its caller. -/
inductive Outcome : Type
  | halted : Frame.Exit → Outcome
  | returned : Frame.State → Outcome

/-- Every field equal except the gas left, which does not grow. -/
def burnRelations : Frame.State.FieldRelations := { machine := { gasLeft := (· ≥ ·) } }

/-- The state after a step that only burns gas. -/
abbrev Burn (s s' : Frame.State) : Prop := Frame.State.Related burnRelations s s'

/-- `burnRelations` with the words `xs` popped off the stack. -/
def popRelations (xs : List U256) : Frame.State.FieldRelations :=
  { machine := { stack := fun before after => before = xs ++ after, gasLeft := (· ≥ ·) } }

/-- The state after a step that pops `xs` and burns gas. -/
abbrev PopBurn (xs : List U256) (s s' : Frame.State) : Prop :=
  Frame.State.Related (popRelations xs) s s'

/-- One successful non-jump instruction `n` of a frame running in `ctx`, from `s` to `s'`, at
some program counter, together with the child frame it opens, if any: the instruction goes on
(`next`), or opens a child that finishes at entry (`callDone`) or runs (`callRan`) and the caller
resumes. These are the three continuing constructors of Jaune's `Frame.Run`, read for one
instruction. -/
inductive NodeRun (ctx : CallContext) (s : Frame.State) (n : NextOp) (s' : Frame.State) : Prop
  | next (pc : Nat) :
      NextOp.step ⟨pc, ctx, s⟩ n = .next (pc + n.size) s' → NodeRun ctx s n s'
  | callDone (pc : Nat) {child : Frame} {pending : Pending} {result : Except Fault Frame.Result} :
      NextOp.step ⟨pc, ctx, s⟩ n = .spawn child pending (pc + n.size) →
      enter child = .done result →
      resumeCaller ctx.block.rules child pending result = .ok s' → NodeRun ctx s n s'
  | callRan (pc : Nat) {child : Frame} {pending : Pending} {cr : Frame.Running}
      {raw : Except Fault Frame.Exit} :
      NextOp.step ⟨pc, ctx, s⟩ n = .spawn child pending (pc + n.size) →
      enter child = .run cr → Nonempty (Frame.Run cr (.exit raw)) →
      resumeCaller ctx.block.rules child pending (raw >>= settle child) = .ok s' →
      NodeRun ctx s n s'

/-- A caller that resumes from a child's result had a result and a resumption that did not halt. -/
theorem resumeCaller_ok {rules : ForkRules} {child : Frame} {pending : Pending}
    {result : Except Fault Frame.Result} {state : Frame.State}
    (h : resumeCaller rules child pending result = .ok state) :
    ∃ v, result = .ok v ∧ resume rules pending child.checkpoint v = .ok (.ok state) := by
  unfold resumeCaller at h
  split at h
  · cases h
  · rename_i v
    split at h
    · cases h
    · cases h
    · rename_i hres
      cases h
      exact ⟨v, rfl, hres⟩

/-- The pc a successful non-jump step goes on to is the step's own pc plus the instruction's
size. -/
theorem NextOp.step_pc {pc : Nat} {ctx : CallContext} {s : Frame.State} {n : NextOp}
    {st : Step} (h : NextOp.step ⟨pc, ctx, s⟩ n = st) :
    (∀ pc' s', st = .next pc' s' → pc' = pc + n.size) ∧
      ∀ c p pc', st = .spawn c p pc' → pc' = pc + n.size := by
  have key : ∀ x, (∀ pc' s', Step.ofHalt (pc + n.size) x = .next pc' s' → pc' = pc + n.size) ∧
      ∀ c p pc', Step.ofHalt (pc + n.size) x = .spawn c p pc' → pc' = pc + n.size := by
    intro x
    unfold Step.ofHalt
    split
    · exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
    · exact ⟨fun _ _ h => (by cases h; rfl), fun _ _ _ h => (by cases h)⟩
  subst h
  cases n with
  | message x =>
    simp only [NextOp.step]
    cases MessageOp.step ctx s x with
    | done res => exact key res
    | spawn c p =>
      exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h; rfl)⟩
  | _ => exact key _

/-- **The node step is Jaune's `NextOp.Run`.** -/
theorem NodeRun.toNextOpRun {ctx : CallContext} {s s' : Frame.State} {n : NextOp}
    (run : NodeRun ctx s n s') : NextOp.Run ctx s n s' := by
  cases run with
  | next pc h => exact ⟨pc, _, .inl h⟩
  | callDone pc hs he hr =>
    obtain ⟨v, rfl, hres⟩ := resumeCaller_ok hr
    exact ⟨pc, _, .inr ⟨_, _, v, hs, .done he, hres⟩⟩
  | callRan pc hs he child hr =>
    obtain ⟨v, hv, hres⟩ := resumeCaller_ok hr
    obtain ⟨run⟩ := child
    have hexec := (Frame.run_iff _ _).mp ⟨run⟩
    exact ⟨pc, _, .inr ⟨_, _, v, hs, Frame.Returns.of_run he (by rw [hexec]; exact hv), hres⟩⟩

/-- **Jaune's `NextOp.Run` is the node step**: the two say the same thing. -/
theorem NodeRun.of_nextOpRun {ctx : CallContext} {s s' : Frame.State} {n : NextOp}
    (run : NextOp.Run ctx s n s') : NodeRun ctx s n s' := by
  obtain ⟨pc, pc', h | ⟨child, p, r, h, hret, hres⟩⟩ := run
  · have hpc := (NextOp.step_pc h).1 pc' s' rfl
    subst hpc
    exact .next pc h
  · have hpc := (NextOp.step_pc h).2 child p pc' rfl
    subst hpc
    have hr : ∀ result, result = Except.ok r →
        resumeCaller ctx.block.rules child p result = .ok s' := by
      intro result hres'
      subst hres'
      simp only [resumeCaller, hres]
    cases hret with
    | done he => exact .callDone pc h he (hr _ rfl)
    | @run cr fuel e he hx hs =>
      have hexec : Frame.run cr = .ok e :=
        Frame.run_eq_of_runFueled (fuel := max fuel (cr.state.machine.gasMeasure + 1)) (by omega)
          (Frame.runFueled_run_mono fuel cr (Nat.le_max_left _ _) hx)
      have run : Frame.Run cr (.exit (.ok e)) := hexec ▸ Frame.Run.canonical cr
      exact .callRan pc h he ⟨run⟩ (hr _ (by simp only [bind, Except.bind, hs]))

theorem NodeRun.iff_nextOpRun {ctx : CallContext} {s s' : Frame.State} {n : NextOp} :
    NodeRun ctx s n s' ↔ NextOp.Run ctx s n s' :=
  ⟨NodeRun.toNextOpRun, NodeRun.of_nextOpRun⟩

/-- The run relation of a synthetic tree, with the relation `P` for its nonterminal
instructions. `SFunc.Run` is `P := NodeRun`; a stronger `P` records more about each step (e.g.
which call of the enclosing run its child is). -/
inductive SFunc.RunP (P : CallContext → Frame.State → NextOp → Frame.State → Prop)
    (fs : List SFunc) (ctx : CallContext) : Frame.State → SFunc → Outcome → Prop
  | zero {s s' : Frame.State} {f g : SFunc} {o : Outcome} (d : U256) :
    PopBurn [d, 0] s s' →
    SFunc.RunP P fs ctx s' f o →
    SFunc.RunP P fs ctx s (.branch f g) o
  | succ {s s' : Frame.State} {f g : SFunc} {o : Outcome} (d w : U256) :
    w ≠ 0 →
    PopBurn [d, w] s s' →
    SFunc.RunP P fs ctx s' g o →
    SFunc.RunP P fs ctx s (.branch f g) o
  | toZero {s s' : Frame.State} {f : SFunc} {k : Nat} {o : Outcome} (d : U256) :
    PopBurn [d, 0] s s' →
    SFunc.RunP P fs ctx s' f o →
    SFunc.RunP P fs ctx s (.branchTo f k) o
  | toSucc {s s' : Frame.State} {f g : SFunc} {k : Nat} {o : Outcome} (d w : U256) :
    w ≠ 0 →
    fs[k]? = some g →
    PopBurn [d, w] s s' →
    SFunc.RunP P fs ctx s' g o →
    SFunc.RunP P fs ctx s (.branchTo f k) o
  | last {s : Frame.State} {l : HaltOp} {e : Frame.Exit} :
    HaltOp.step ctx s l = .ok e →
    SFunc.RunP P fs ctx s (.last l) (.halted e)
  | next {s s' : Frame.State} {n : NextOp} {f : SFunc} {o : Outcome} :
    P ctx s n s' →
    SFunc.RunP P fs ctx s' f o →
    SFunc.RunP P fs ctx s (.next n f) o
  | dest {s s' : Frame.State} {f : SFunc} {o : Outcome} :
    Burn s s' →
    SFunc.RunP P fs ctx s' f o →
    SFunc.RunP P fs ctx s (.dest f) o
  | jump {s s' : Frame.State} {k : Nat} {f : SFunc} {o : Outcome} (d : U256) :
    fs[k]? = some f →
    PopBurn [d] s s' →
    SFunc.RunP P fs ctx s' f o →
    SFunc.RunP P fs ctx s (.jump k) o
  | ret {s s' : Frame.State} (d : U256) :
    PopBurn [d] s s' →
    SFunc.RunP P fs ctx s .ret (.returned s')
  | callHalt {s s' : Frame.State} {e : Frame.Exit} {k : Nat} {f g : SFunc} (d : U256) :
    fs[k]? = some g →
    PopBurn [d] s s' →
    SFunc.RunP P fs ctx s' g (.halted e) →
    SFunc.RunP P fs ctx s (.callNext k f) (.halted e)
  | callRet {s s' s'' : Frame.State} {k : Nat} {f g : SFunc} {o : Outcome} (d : U256) :
    fs[k]? = some g →
    PopBurn [d] s s' →
    SFunc.RunP P fs ctx s' g (.returned s'') →
    SFunc.RunP P fs ctx s'' f o →
    SFunc.RunP P fs ctx s (.callNext k f) o
  | pcAt {s s' : Frame.State} {p : Nat} {f : SFunc} {o : Outcome} :
    P ctx s (.plain .pc) s' →
    NextOp.step ⟨p, ctx, s⟩ (.plain .pc) = .next (p + 1) s' →
    SFunc.RunP P fs ctx s' f o →
    SFunc.RunP P fs ctx s (.pcAt p f) o

/-- The run relation of a synthetic tree over Jaune's instruction steps (`NextOp.Run`, equivalent
to the node step `NodeRun` by `NodeRun.iff_nextOpRun`). -/
abbrev SFunc.Run (fs : List SFunc) (ctx : CallContext) :
    Frame.State → SFunc → Outcome → Prop :=
  SFunc.RunP NextOp.Run fs ctx

/-- A run under a step relation is a run under any weaker one. -/
theorem SFunc.RunP.mono {P Q : CallContext → Frame.State → NextOp → Frame.State → Prop}
    (hPQ : ∀ {c s n s'}, P c s n s' → Q c s n s')
    {fs : List SFunc} {ctx : CallContext} {s : Frame.State} {f : SFunc} {o : Outcome}
    (run : SFunc.RunP P fs ctx s f o) : SFunc.RunP Q fs ctx s f o := by
  induction run with
  | zero d pop _ ih => exact .zero d pop ih
  | succ d w hnz pop _ ih => exact .succ d w hnz pop ih
  | toZero d pop _ ih => exact .toZero d pop ih
  | toSucc d w hnz lookup pop _ ih => exact .toSucc d w hnz lookup pop ih
  | last h => exact .last h
  | next h _ ih => exact .next (hPQ h) ih
  | dest burn _ ih => exact .dest burn ih
  | jump d lookup pop _ ih => exact .jump d lookup pop ih
  | ret d pop => exact .ret d pop
  | callHalt d lookup pop _ ih => exact .callHalt d lookup pop ih
  | callRet d lookup pop _ _ ihRun ihTail => exact .callRet d lookup pop ihRun ihTail
  | pcAt h hpc _ ih => exact .pcAt (hPQ h) hpc ih

/-- A whole frame: entry `0` runs from the frame's state and stops with `e`. -/
def SProg.RunP (P : CallContext → Frame.State → NextOp → Frame.State → Prop) (fs : List SFunc)
    (ctx : CallContext) (s : Frame.State) (e : Frame.Exit) : Prop :=
  ∃ f, fs[0]? = some f ∧ SFunc.RunP P fs ctx s f (.halted e)

/-- A whole frame over Jaune's instruction steps. -/
abbrev SProg.Run (fs : List SFunc) (ctx : CallContext) (s : Frame.State) (e : Frame.Exit) :
    Prop :=
  SProg.RunP NextOp.Run fs ctx s e

theorem SProg.RunP.mono {P Q : CallContext → Frame.State → NextOp → Frame.State → Prop}
    (hPQ : ∀ {c s n s'}, P c s n s' → Q c s n s')
    {fs : List SFunc} {ctx : CallContext} {s : Frame.State} {e : Frame.Exit}
    (run : SProg.RunP P fs ctx s e) : SProg.RunP Q fs ctx s e := by
  obtain ⟨f, hf, r⟩ := run
  exact ⟨f, hf, r.mono hPQ⟩

end Blanc.Lift
