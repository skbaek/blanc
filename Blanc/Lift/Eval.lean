import Blanc.Lift.Basic
import Blanc.Lift.EvalBase

/-!
# Gas-blind evaluation of lifted trees

`SFunc.Eval R fs W ctx a f e c H`: in the program `fs`, the world `W` and the context `ctx`, the
tree `f` started from the core `a` ends as `e`, for a gas bound `c` (`Core.memGas` says how memory
growth is counted), doing at least the acts of `H`. The rules mirror `SFunc.RunP`
(`Blanc/Lift/Basic.lean`) with two differences. `GAS; STATICCALL` is one rule, read off `R`, and it
asks that the code be stuck after a failed call. And two rules forget: `weaken` raises the bound and
drops acts, `forget` turns a failing end into `stuck` at no cost.

The theorems on it (`Blanc/Lift/SiteIn.lean` places the first in a frame of deployed code, as
`Cert.eval_back`):

```
-- reading a run back (Blanc/Lift/EvalBack.lean)
theorem SFunc.Eval.back (sound : R.SoundIn P Did W ctx)
    (steps : ∀ {s n t}, P ctx s n t → NextOp.Run ctx s n t)
    (hashes : ∀ {s off size S t}, s.machine.stack = off :: size :: S →
      P ctx s (.plain .keccak256) t → Did (.hash (s.machine.memory.read off.toNat size.toNat).1))
    (ev : SFunc.Eval R fs W ctx a f e c H) (at_ : a.At W s)
    (run : SFunc.RunP P fs ctx s f o) (goes : o.Goes) :
    e.Matches W o ∧ ∀ x ∈ H, Did x

-- running forward (Blanc/Lift/EvalForth.lean)
theorem Cert.eval_forth (runs : Cert.Runs code q) (hcode : ctx.code = code) (place : Place V)
    (live : R.LiveAt V W ctx) (entry : q.prog[0]? = some f)
    (ev : SFunc.Eval R q.prog W ctx a f e c H) (on : V ⟨0, ctx, s⟩) (at_ : a.At W s)
    (word : s.machine.gasLeft < 2 ^ 256) (gas : c + e.memGas ≤ s.machine.gasLeft + a.memGas)
    (halts : (∃ out size, e = .finished out size) ∨ ∃ out size, e = .reverted out size) :
    ∃ x, Frame.run ⟨0, ctx, s⟩ = .ok x ∧ e.Exits W x ∧
      s.machine.gasLeft + a.memGas ≤ x.state.machine.gasLeft + e.memGas + c
```
-/

namespace Blanc.Lift

open Jaune

/-- Prepend straight code to a tree. -/
def SFunc.nexts : List NextOp → SFunc → SFunc
  | [], f => f
  | n :: ns, f => .next n (SFunc.nexts ns f)

/-- **Gas-blind evaluation of a lifted tree.** -/
inductive SFunc.Eval (R : CallRule) (fs : List SFunc) (W : World) (ctx : CallContext) :
    Core → SFunc → End → Nat → List Act → Prop
  | next {a b : Core} {n : NextOp} {f : SFunc} {e : End} {c k : Nat} {H : List Act} :
      Quiet W ctx a n c b → SFunc.Eval R fs W ctx b f e k H →
      SFunc.Eval R fs W ctx a (.next n f) e (c + k) H
  | keccak {a b : Core} {off size : U256} {S : List U256} {f : SFunc} {e : End} {c k : Nat}
      {H : List Act} :
      a.stack = off :: size :: S → Quiet W ctx a (.plain .keccak256) c b →
      SFunc.Eval R fs W ctx b f e k H →
      SFunc.Eval R fs W ctx a (.next (.plain .keccak256) f) e (c + k)
        (.hash (a.memory.read off.toNat size.toNat).1 :: H)
  /-- A call with an answer. After a failed one, whatever its return data, the code is stuck. -/
  | call {a : Core} {out : Bytes} {f : SFunc} {e : End} {c k : Nat} {H H' : List Act} :
      R.answers a out c H →
      (∀ out', SFunc.Eval R fs W ctx (a.callDone 0 out') f .stuck 0 []) →
      SFunc.Eval R fs W ctx (a.callDone 1 out) f e k H' →
      SFunc.Eval R fs W ctx a (.next (.plain .gas) (.next (.message .staticcall) f)) e (c + k)
        (H ++ H')
  /-- A call that cannot succeed. -/
  | refused {a : Core} {f : SFunc} :
      R.refuses a →
      (∀ out', SFunc.Eval R fs W ctx (a.callDone 0 out') f .stuck 0 []) →
      SFunc.Eval R fs W ctx a (.next (.plain .gas) (.next (.message .staticcall) f)) .stuck 0 []
  | pcAt {a : Core} {p : Nat} {f : SFunc} {e : End} {k : Nat} {H : List Act} :
      a.stack.length < 1024 →
      SFunc.Eval R fs W ctx { a with stack := p.toU256 :: a.stack } f e k H →
      SFunc.Eval R fs W ctx a (.pcAt p f) e (2 + k) H
  | dest {a : Core} {f : SFunc} {e : End} {k : Nat} {H : List Act} :
      SFunc.Eval R fs W ctx a f e k H → SFunc.Eval R fs W ctx a (.dest f) e (1 + k) H
  | zero {a : Core} {d : U256} {S : List U256} {f g : SFunc} {e : End} {k : Nat} {H : List Act} :
      a.stack = d :: 0 :: S → SFunc.Eval R fs W ctx { a with stack := S } f e k H →
      SFunc.Eval R fs W ctx a (.branch f g) e (10 + k) H
  | succ {a : Core} {d w : U256} {S : List U256} {f g : SFunc} {e : End} {k : Nat}
      {H : List Act} :
      w ≠ 0 → a.stack = d :: w :: S → SFunc.Eval R fs W ctx { a with stack := S } g e k H →
      SFunc.Eval R fs W ctx a (.branch f g) e (10 + k) H
  | toZero {a : Core} {d : U256} {S : List U256} {f : SFunc} {i : Nat} {e : End} {k : Nat}
      {H : List Act} :
      a.stack = d :: 0 :: S → SFunc.Eval R fs W ctx { a with stack := S } f e k H →
      SFunc.Eval R fs W ctx a (.branchTo f i) e (10 + k) H
  | toSucc {a : Core} {d w : U256} {S : List U256} {f g : SFunc} {i : Nat} {e : End} {k : Nat}
      {H : List Act} :
      w ≠ 0 → fs[i]? = some g → a.stack = d :: w :: S →
      SFunc.Eval R fs W ctx { a with stack := S } g e k H →
      SFunc.Eval R fs W ctx a (.branchTo f i) e (10 + k) H
  | jump {a : Core} {d : U256} {S : List U256} {f : SFunc} {i : Nat} {e : End} {k : Nat}
      {H : List Act} :
      fs[i]? = some f → a.stack = d :: S → SFunc.Eval R fs W ctx { a with stack := S } f e k H →
      SFunc.Eval R fs W ctx a (.jump i) e (8 + k) H
  | ret {a : Core} {d : U256} {S : List U256} :
      a.stack = d :: S → SFunc.Eval R fs W ctx a .ret (.returned { a with stack := S }) 8 []
  /-- A callee that returns: its summary, then the code after it. -/
  | callRet {a b : Core} {d : U256} {S : List U256} {i : Nat} {f g : SFunc} {e : End} {c k : Nat}
      {H H' : List Act} :
      fs[i]? = some g → a.stack = d :: S →
      SFunc.Eval R fs W ctx { a with stack := S } g (.returned b) c H →
      SFunc.Eval R fs W ctx b f e k H' →
      SFunc.Eval R fs W ctx a (.callNext i f) e (8 + c + k) (H ++ H')
  /-- A callee that ends the frame, or is stuck. -/
  | callHalt {a : Core} {d : U256} {S : List U256} {i : Nat} {f g : SFunc} {e : End} {k : Nat}
      {H : List Act} :
      fs[i]? = some g → a.stack = d :: S → e.Halts →
      SFunc.Eval R fs W ctx { a with stack := S } g e k H →
      SFunc.Eval R fs W ctx a (.callNext i f) e (8 + k) H
  | stop {a : Core} {size : Nat} :
      a.memory.size ≤ size → SFunc.Eval R fs W ctx a (.last .stop) (.finished [] size) 0 []
  | return_ {a : Core} {off n : U256} {S : List U256} {size : Nat} :
      a.stack = off :: n :: S → (a.memory.extend off.toNat n.toNat).size ≤ size →
      SFunc.Eval R fs W ctx a (.last .return_)
        (.finished (a.memory.read off.toNat n.toNat).1 size) 0 []
  | revert {a : Core} {off n : U256} {S : List U256} {size : Nat} :
      a.stack = off :: n :: S → (a.memory.extend off.toNat n.toNat).size ≤ size →
      SFunc.Eval R fs W ctx a (.last .revert)
        (.reverted (a.memory.read off.toNat n.toNat).1 size) 0 []
  /-- Any `REVERT` neither finishes nor returns, whatever the stack. -/
  | revertStuck {a : Core} : SFunc.Eval R fs W ctx a (.last .revert) .stuck 0 []
  | undefined {a : Core} : SFunc.Eval R fs W ctx a .undefined .stuck 0 []
  | weaken {a : Core} {f : SFunc} {e : End} {c k : Nat} {H H' : List Act} :
      SFunc.Eval R fs W ctx a f e c H → c ≤ k → H' ⊆ H → SFunc.Eval R fs W ctx a f e k H'
  | forget {a : Core} {f : SFunc} {e : End} {c : Nat} {H : List Act} :
      SFunc.Eval R fs W ctx a f e c H → e.Fails → SFunc.Eval R fs W ctx a f .stuck 0 []

/-- Straight code in front of a tree. -/
theorem SFunc.Eval.straight {R : CallRule} {fs : List SFunc} {W : World} {ctx : CallContext}
    {a b : Core} {ns : List NextOp} {f : SFunc} {e : End} {c k : Nat} {H H' : List Act}
    (line : Straight W ctx a ns b c H) (rest : SFunc.Eval R fs W ctx b f e k H') :
    SFunc.Eval R fs W ctx a (SFunc.nexts ns f) e (c + k) (H ++ H') := by
  induction line with
  | nil => rw [Nat.zero_add]; exact rest
  | next quiet _ ih => rw [Nat.add_assoc]; exact .next quiet (ih rest)
  | keccak stack quiet _ ih => rw [Nat.add_assoc]; exact .keccak stack quiet (ih rest)

/-! ## Ends of a real run -/

/-- The run finished the frame, or returned to its caller. -/
def Outcome.Goes : Outcome → Prop
  | .halted (.finished ..) | .returned _ => True
  | _ => False

/-- The run ended as the evaluation says. -/
def End.Matches (W : World) : End → Outcome → Prop
  | e, .halted x => e.Exits W x
  | .returned b, .returned t => b.At W t
  | _, .returned _ => False

end Blanc.Lift
