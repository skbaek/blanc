import Blanc.Lift.EvalBase
import Blanc.NativePilot.Compiler.OptSoundness

/-!
# Gas-blind evaluation of native programs

`FuncOpt.Eval R rs W ctx i a f e c H` is `SFunc.Eval` (`Blanc/Lift/Eval.lean`) on the compiler's
syntax: the code `f`, inside routine `i` of `rs`, started from the core `a`, ends as `e`, for a gas
bound `c`, hashing at least the strings of `H`. A jump here is the push, the jump and the
`JUMPDEST`, at the prices of `FuncOpt.RunExact`. The syntax has no callee, so no evaluation ends in
`returned`: a routine that returns by a jump is summarised with the evaluation of what follows it as
a hypothesis.

The theorems on it:

```
-- running forward; ProgOpt.compile_run_eq then gives Jaune's Frame.run on the bytes
theorem FuncOpt.Eval.forth (live : R.Live W ctx) (rules : WalkRules ctx.block.fork)
    (ev : FuncOpt.Eval R rs W ctx i a f e c H) (at_ : a.At W s)
    (word : s.machine.gasLeft < 2 ^ 256)
    (gas : c + e.memGas ≤ s.machine.gasLeft + a.memGas)
    (halts : e = .finished out size ∨ e = .reverted out size) :
    ∃ x, FuncOpt.RunExact rs ctx i s f (.exit (.ok x)) ∧ e.Exits W x ∧
      s.machine.gasLeft + a.memGas ≤ x.state.machine.gasLeft + e.memGas + c

-- reading a run back; the layout premises are those of FuncOpt.compile_sound
theorem FuncOpt.Eval.back {p : ProgOpt} (hprog : p.compile = some bs)
    (hcode : ctx.code = ByteArray.mk bs.toArray) (sound : R.SoundIn (SiteIn T) (HashedIn T) W ctx)
    (ev : FuncOpt.Eval R p.routines W ctx i a f e c H) (at_ : a.At W s)
    (emitted : f.emit (solveTable p.routines) canFall pc = some cp) (... slice, noPushBefore, next)
    (run : Frame.Run ⟨pc, ctx, s⟩ (.exit (.ok (.finished out t)))) (here : VisitOf T ⟨_, _, run⟩) :
    e.Exits W (.finished out t) ∧ ∀ x ∈ H, HashedIn T x
```
-/

namespace Blanc.NativePilot.Compiler

open Jaune Blanc.Lift

/-- **Gas-blind evaluation of native code**, inside routine `i` of `rs`. -/
inductive FuncOpt.Eval (R : CallRule) (rs : List RoutineOpt) (W : World) (ctx : CallContext) :
    Nat → Core → FuncOpt → End → Nat → List Bytes → Prop
  | next {i : Nat} {a b : Core} {n : NextOp} {f : FuncOpt} {e : End} {c k : Nat}
      {H : List Bytes} :
      Quiet W ctx a n c b → FuncOpt.Eval R rs W ctx i b f e k H →
      FuncOpt.Eval R rs W ctx i a (.next n f) e (c + k) H
  | keccak {i : Nat} {a b : Core} {off size : U256} {S : List U256} {f : FuncOpt} {e : End}
      {c k : Nat} {H : List Bytes} :
      a.stack = off :: size :: S → Quiet W ctx a (.plain .keccak256) c b →
      FuncOpt.Eval R rs W ctx i b f e k H →
      FuncOpt.Eval R rs W ctx i a (.next (.plain .keccak256) f) e (c + k)
        ((a.memory.read off.toNat size.toNat).1 :: H)
  /-- A call with an answer. After a failed one, whatever its return data, the code is stuck. -/
  | call {i : Nat} {a : Core} {out : Bytes} {f : FuncOpt} {e : End} {c k : Nat}
      {H H' : List Bytes} :
      R.answers a out c H →
      (∀ out', FuncOpt.Eval R rs W ctx i (a.callDone 0 out') f .stuck 0 []) →
      FuncOpt.Eval R rs W ctx i (a.callDone 1 out) f e k H' →
      FuncOpt.Eval R rs W ctx i a (.next (.plain .gas) (.next (.message .staticcall) f)) e (c + k)
        (H ++ H')
  /-- A call that cannot succeed. -/
  | refused {i : Nat} {a : Core} {f : FuncOpt} :
      R.refuses a →
      (∀ out', FuncOpt.Eval R rs W ctx i (a.callDone 0 out') f .stuck 0 []) →
      FuncOpt.Eval R rs W ctx i a (.next (.plain .gas) (.next (.message .staticcall) f)) .stuck 0 []
  | branchZero {i : Nat} {a : Core} {S : List U256} {f g : FuncOpt} {e : End} {k : Nat}
      {H : List Bytes} :
      a.stack = 0 :: S → S.length + 1 < 1024 →
      FuncOpt.Eval R rs W ctx i { a with stack := S } f e k H →
      FuncOpt.Eval R rs W ctx i a (.branch f g) e (13 + k) H
  | branchSucc {i : Nat} {a : Core} {w : U256} {S : List U256} {f g : FuncOpt} {e : End} {k : Nat}
      {H : List Bytes} :
      w ≠ 0 → a.stack = w :: S → S.length + 1 < 1024 →
      FuncOpt.Eval R rs W ctx i { a with stack := S } g e k H →
      FuncOpt.Eval R rs W ctx i a (.branch f g) e (14 + k) H
  | jumpIfZero {i : Nat} {a : Core} {S : List U256} {j : Nat} {f : FuncOpt} {e : End} {k : Nat}
      {H : List Bytes} :
      a.stack = 0 :: S → S.length + 1 < 1024 →
      FuncOpt.Eval R rs W ctx i { a with stack := S } f e k H →
      FuncOpt.Eval R rs W ctx i a (.jumpIf j f) e (13 + k) H
  | jumpIfSucc {i : Nat} {a : Core} {w : U256} {S : List U256} {j : Nat} {r : RoutineOpt}
      {f : FuncOpt} {e : End} {k : Nat} {H : List Bytes} :
      w ≠ 0 → a.stack = w :: S → S.length + 1 < 1024 → rs[j]? = some r → r.entryDest = true →
      FuncOpt.Eval R rs W ctx j { a with stack := S } r.body e k H →
      FuncOpt.Eval R rs W ctx i a (.jumpIf j f) e (14 + k) H
  | call_ {i : Nat} {a : Core} {j : Nat} {r : RoutineOpt} {e : End} {k : Nat} {H : List Bytes} :
      rs[j]? = some r → r.entryDest = true → a.stack.length < 1024 →
      FuncOpt.Eval R rs W ctx j a r.body e k H →
      FuncOpt.Eval R rs W ctx i a (.call j) e (12 + k) H
  /-- Falling into the next routine, whether or not it begins with a `JUMPDEST`. -/
  | fallthrough {i : Nat} {a : Core} {r : RoutineOpt} {e : End} {k : Nat} {H : List Bytes} :
      rs[i + 1]? = some r → FuncOpt.Eval R rs W ctx (i + 1) a r.body e k H →
      FuncOpt.Eval R rs W ctx i a .fallthrough e (1 + k) H
  | stop {i : Nat} {a : Core} {size : Nat} :
      a.memory.size ≤ size → FuncOpt.Eval R rs W ctx i a (.last .stop) (.finished [] size) 0 []
  | return_ {i : Nat} {a : Core} {off n : U256} {S : List U256} {size : Nat} :
      a.stack = off :: n :: S → (a.memory.extend off.toNat n.toNat).size ≤ size →
      FuncOpt.Eval R rs W ctx i a (.last .return_)
        (.finished (a.memory.read off.toNat n.toNat).1 size) 0 []
  | revert {i : Nat} {a : Core} {off n : U256} {S : List U256} {size : Nat} :
      a.stack = off :: n :: S → (a.memory.extend off.toNat n.toNat).size ≤ size →
      FuncOpt.Eval R rs W ctx i a (.last .revert)
        (.reverted (a.memory.read off.toNat n.toNat).1 size) 0 []
  /-- Any `REVERT` does not finish, whatever the stack. -/
  | revertStuck {i : Nat} {a : Core} : FuncOpt.Eval R rs W ctx i a (.last .revert) .stuck 0 []
  | weaken {i : Nat} {a : Core} {f : FuncOpt} {e : End} {c k : Nat} {H H' : List Bytes} :
      FuncOpt.Eval R rs W ctx i a f e c H → c ≤ k → H' ⊆ H →
      FuncOpt.Eval R rs W ctx i a f e k H'
  | forget {i : Nat} {a : Core} {f : FuncOpt} {e : End} {c : Nat} {H : List Bytes} :
      FuncOpt.Eval R rs W ctx i a f e c H → e.Fails → FuncOpt.Eval R rs W ctx i a f .stuck 0 []

/-- Straight code in front of native code. -/
theorem FuncOpt.Eval.straight {R : CallRule} {rs : List RoutineOpt} {W : World}
    {ctx : CallContext} {i : Nat} {a b : Core} {ns : Line} {f : FuncOpt} {e : End} {c k : Nat}
    {H H' : List Bytes} (line : Straight W ctx a ns b c H)
    (rest : FuncOpt.Eval R rs W ctx i b f e k H') :
    FuncOpt.Eval R rs W ctx i a (prependOpt ns f) e (c + k) (H ++ H') := by
  induction line with
  | nil => rw [Nat.zero_add]; exact rest
  | next quiet _ ih => rw [Nat.add_assoc]; exact .next quiet (ih rest)
  | keccak stack quiet _ ih => rw [Nat.add_assoc]; exact .keccak stack quiet (ih rest)

end Blanc.NativePilot.Compiler
