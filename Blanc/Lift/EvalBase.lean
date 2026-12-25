import Blanc.Chain.StaticWorld
import Blanc.Lift.Basic
import Blanc.Lift.GasReach

/-!
# Gas-blind evaluation: the parts every program syntax shares

A program is proved correct once, against a relation that says how its tree evaluates: which stack,
memory and return data it goes through and how it ends. That relation never mentions the gas left.
It carries two by-products instead, an upper bound on the gas and a list of what was done that a
proof may ask about: the strings hashed and the calls that succeeded (`Act`). This
file has the vocabulary; `Blanc/Lift/Eval.lean` has the relation on lifted trees (`SFunc.Eval`), and
the native compiler has its sister on its own syntax. For each syntax one theorem reads a finished
real run back into the relation, at any gas, and one runs the program forward when the gas covers
the bound.

* `Core`: stack, memory and return data. `Core.At W a s`: the real state `s` has core `a`, and its
  world keeps what matters of `W` (`WorldKept`). `W` is fixed throughout: these programs store
  nothing and log nothing. Equality would be too much, since unknown code that they call
  statically may still move an account's value to itself.
* `memGas a`: what the memory of `a` has cost so far. A cost bound `c` never contains memory growth.
  A stretch from `a` to `b` with bound `c` needs `c + memGas b ≤ gas left + memGas a`, and loses at
  most `c` of that sum. Bounds therefore add, whatever the memory does.
* `Quiet W ctx a n c b`: the instruction `n` takes `a` to `b` for at most `c`, read in both
  directions. `Straight`: the same for a list of instructions, with what they hash.
* `End`: how an evaluation ends. `stuck` is every way of neither finishing nor returning. It covers
  `INVALID`, and may be used for a `REVERT` when nobody asks for its data.
* `CallRule`: what is known of `GAS; STATICCALL` in a state: the reply, its price and the
  acts to list, or that no reply can come. `SoundIn` is what reading a run back needs and
  `Live` what running forward needs, so a premise that a call succeeds reaches `Live` only.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-! ## Acts -/

/-- **What an evaluation lists of a run.** `hash x`: a `KECCAK256` of the string `x`.
`call target input`: a static call that ran the code of `target`, as `target`, on `input`, and
succeeded. `Act.In` (`Blanc/Lift/SiteIn.lean`) finds them in a real run. -/
inductive Act
  | hash (x : Bytes)
  | call (target : Address) (input : Bytes)

/-! ## States -/

/-- What an evaluation tracks of a frame: no gas, no access lists, and not the world, which is
fixed. -/
structure Core where
  stack : List U256
  memory : Memory
  returnData : Bytes

/-- The real state `s` has the core `a`, in a world that keeps `W`. -/
structure Core.At (W : World) (a : Core) (s : Frame.State) : Prop where
  stack : s.machine.stack = a.stack
  memory : s.machine.memory = a.memory
  returnData : s.machine.returnData = a.returnData
  world : WorldKept W s.world

/-- What the memory of `a` has cost since the frame began. -/
def Core.memGas (a : Core) : Nat := calculateMemoryGasCost a.memory.size

/-- The caller resumed after a `STATICCALL`, from the state `a` at the `GAS` before it: the five
operands give way to `flag`, `out` is the return data, and the output window holds as much of it as
fits. (With fewer operands the call halts, and the value given here means nothing.) -/
def Core.callDone (a : Core) (flag : U256) (out : Bytes) : Core :=
  match a.stack with
  | _callee :: ii :: size :: oi :: os :: rest =>
    { stack := flag :: rest
      memory := (a.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write oi.toNat
        (out.take os.toNat)
      returnData := out }
  | _ => a

/-! ## Instructions -/

/-- **One instruction, read in both directions.** In the context `ctx` and the world `W`, `n` takes
`a` to `b`. `forth`: with enough gas it does, at every program counter, for at most `c` besides
memory growth, and hands out no gas. `back`: whatever gas a real step had, it went from `a` to
`b`. -/
structure Quiet (W : World) (ctx : CallContext) (a : Core) (n : NextOp) (c : Nat) (b : Core) :
    Prop where
  grows : a.memory.size ≤ b.memory.size
  forth : ∀ s, a.At W s → c + b.memGas ≤ s.machine.gasLeft + a.memGas →
    ∃ t, (∀ pc, NextOp.step ⟨pc, ctx, s⟩ n = .next (pc + n.size) t) ∧ b.At W t ∧
      s.machine.gasLeft + a.memGas ≤ t.machine.gasLeft + b.memGas + c ∧
      t.machine.gasLeft ≤ s.machine.gasLeft
  back : ∀ s t, a.At W s → NextOp.Run ctx s n t → b.At W t

/-- **A stretch of straight code**, instruction by instruction: from `a` to `b` for at most `c`,
doing the acts of `H`. Both program syntaxes prepend such a stretch
(`SFunc.Eval.straight`). -/
inductive Straight (W : World) (ctx : CallContext) :
    Core → List NextOp → Core → Nat → List Act → Prop
  | nil (a : Core) : Straight W ctx a [] a 0 []
  | next {a b d : Core} {n : NextOp} {ns : List NextOp} {c k : Nat} {H : List Act} :
      Quiet W ctx a n c b → Straight W ctx b ns d k H → Straight W ctx a (n :: ns) d (c + k) H
  | keccak {a b d : Core} {off size : U256} {S : List U256} {ns : List NextOp} {c k : Nat}
      {H : List Act} :
      a.stack = off :: size :: S → Quiet W ctx a (.plain .keccak256) c b →
      Straight W ctx b ns d k H →
      Straight W ctx a (.plain .keccak256 :: ns) d (c + k)
        (.hash (a.memory.read off.toNat size.toNat).1 :: H)

/-! ## Ends -/

/-- How an evaluation ends. `finished` and `reverted` give the output and a bound on the size of the
memory at the end. `returned` is a callee going back to its caller, for syntaxes that have callees.
`stuck` says only that the code neither finishes nor returns. -/
inductive End
  | finished (out : Bytes) (size : Nat)
  | reverted (out : Bytes) (size : Nat)
  | returned (b : Core)
  | stuck

/-- What the memory has cost at the end. -/
def End.memGas : End → Nat
  | .finished _ size | .reverted _ size => calculateMemoryGasCost size
  | .returned b => b.memGas
  | .stuck => 0

/-- The end stops the frame, or is `stuck`: no caller goes on from it. -/
def End.Halts : End → Prop
  | .returned _ => False
  | _ => True

/-- The end neither finishes nor returns. -/
def End.Fails : End → Prop
  | .reverted .. | .stuck => True
  | _ => False

/-- The frame's exit is the one the end tells. Nothing is an exit of `stuck` or `returned`. -/
def End.Exits (W : World) : End → Frame.Exit → Prop
  | .finished out _, .finished out' t => out' = out ∧ WorldKept W t.world
  | .reverted out _, .reverted out' _ => out' = out
  | _, _ => False

/-! ## Calls -/

/-- The state after `GAS`, two gas later. -/
def gasPushed (s : Frame.State) : Frame.State :=
  wordPost s ((s.machine.gasLeft - Gas.base).toU256 :: s.machine.stack) Gas.base

/-- **What is known of a call** made by `GAS; STATICCALL` from a core `a`, given at the `GAS`.
`answers a out c H`: a call that succeeds replies `out`; the two instructions and the callee cost
at most `c` besides the caller's memory growth; the acts of `H` are done, the callee's included.
`refuses a`: no call from `a` succeeds. -/
structure CallRule where
  answers : Core → Bytes → Nat → List Act → Prop
  refuses : Core → Prop

/-- No call is known: for code that makes none. -/
def CallRule.none : CallRule := ⟨fun _ _ _ _ => False, fun _ => False⟩

/-- What either rule knows. -/
def CallRule.or (R R' : CallRule) : CallRule :=
  ⟨fun a out c H => R.answers a out c H ∨ R'.answers a out c H, fun a => R.refuses a ∨ R'.refuses a⟩

/-- **What reading a run back needs of a call rule.** `P` is the step relation of the run (for a
lifted run `StepIn T`) and `Did` holds of the acts found in it. Every call may fail, at any gas:
a call from a state with an answer gave that answer or flag 0, with any return data. -/
structure CallRule.SoundIn (R : CallRule)
    (P : CallContext → Frame.State → NextOp → Frame.State → Prop) (Did : Act → Prop)
    (W : World) (ctx : CallContext) : Prop where
  answers : ∀ {a out c H}, R.answers a out c H → ∀ {s s' t}, a.At W s →
    P ctx s (.plain .gas) s' → P ctx s' (.message .staticcall) t →
    ((a.callDone 1 out).At W t ∧ ∀ x ∈ H, Did x) ∨ ∃ out', (a.callDone 0 out').At W t
  refuses : ∀ {a}, R.refuses a → ∀ {s s' t}, a.At W s →
    P ctx s (.plain .gas) s' → P ctx s' (.message .staticcall) t →
    ∃ out', (a.callDone 0 out').At W t

/-- **What running forward needs of a call rule**: with enough gas both instructions run, and the
call gives its answer. The gas is below `2 ^ 256`, because `GAS` pushes it as a word, and that word
is what the callee is given at most. -/
def CallRule.Live (R : CallRule) (W : World) (ctx : CallContext) : Prop :=
  ∀ {a out c H}, R.answers a out c H → ∀ {s}, a.At W s → s.machine.gasLeft < 2 ^ 256 →
    c + (a.callDone 1 out).memGas ≤ s.machine.gasLeft + a.memGas →
    (∀ pc, NextOp.step ⟨pc, ctx, s⟩ (.plain .gas) = .next (pc + 1) (gasPushed s)) ∧
    ∃ t, NextOp.Run ctx (gasPushed s) (.message .staticcall) t ∧ (a.callDone 1 out).At W t ∧
      s.machine.gasLeft + a.memGas ≤ t.machine.gasLeft + (a.callDone 1 out).memGas + c ∧
      t.machine.gasLeft ≤ s.machine.gasLeft

end Blanc.Lift
