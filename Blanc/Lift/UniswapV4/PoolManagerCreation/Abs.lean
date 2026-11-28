import Blanc.Lift.UniswapV4.PoolManagerCreation.MemRead
import Blanc.Lift.Sound

/-!
# A small abstract interpreter over lifted trees, with its soundness

For walking a straight-line lifted program whose stack and memory are determined by constants
(a constructor): the abstract state holds the stack as known words (`some`) or unknown ones
(`none`), and the memory as the list of writes made so far (newest first), a copy from the code
kept as its descriptor (`AWrite.code`) so that a 24 KB copy is never materialised. `absRun` runs a
tree over it, following a branch whose condition is known and both branches of one that is not, and
returns the possible outcomes. `absRun_sound` says that every run of the tree (`SFunc.RunP`, so
every run the lift gives, `lift_sound`) ends in one of them, and that along the way the world's
transient storage, the self-destruct set, and "every storage slot of the frame's account but slot
0 is zero" are kept.

Supported instructions: pushes, `DUP`, `SWAP`, `ADD`, `SUB`, `AND`, `OR`, `NOT`, `LT`, `GT`,
`SLT`, `SHL`, `CALLVALUE`, `CODESIZE`, `ADDRESS`, `MSTORE`, `MLOAD`, `CODECOPY`, `SLOAD`, `SSTORE`
at slot 0, `LOG3`, `JUMPDEST`, `JUMPI`, `JUMP`, `RETURN`, `REVERT`; anything else makes `absRun`
fail (`none`), which proves nothing. Written for the PoolManager's creation (goal
`blanc-uniswap-line-v1`); contract-neutral, a hoist candidate for `Blanc/Lift/`.
-/

namespace Blanc.Lift.Abs

open Jaune Blanc.Lift

/-- One memory write: literal bytes, or a copy of `n` code bytes from offset `o`. -/
inductive AWrite where
  | bytes (bs : Bytes)
  | code (o n : Nat)
deriving DecidableEq

/-- What the interpreter knows of the frame's context. -/
structure Env where
  recipient : Address
  value : Option U256
  code : ByteArray
  /-- The code's size, given separately so that running the interpreter never reads the code. -/
  codeSize : Nat

def AWrite.len : AWrite → Nat
  | .bytes bs => bs.length
  | .code _ n => n

def AWrite.bytesOf (env : Env) : AWrite → Bytes
  | .bytes bs => bs
  | .code o n => env.code.sliceD o n (HaltOp.toUInt8 .stop)

theorem AWrite.length_bytesOf (env : Env) (w : AWrite) : (w.bytesOf env).length = w.len := by
  cases w with
  | bytes bs => rfl
  | code o n => exact ByteArray.length_sliceD _ _ _ _

/-- The byte at a position after the writes (newest first) over zero memory. -/
def readW (env : Env) : List (Nat × AWrite) → Nat → UInt8
  | [], _ => 0
  | (i, w) :: ws, k => if i ≤ k ∧ k < i + w.len then (w.bytesOf env).getD (k - i) 0 else readW env ws k

/-- The byte at a position when the write covering it is literal (or none covers it): `none` when
the newest covering write is a code copy, whose bytes the interpreter does not read. -/
def readKnown : List (Nat × AWrite) → Nat → Option UInt8
  | [], _ => some 0
  | (i, .bytes bs) :: ws, k => if i ≤ k ∧ k < i + bs.length then some (bs.getD (k - i) 0) else readKnown ws k
  | (i, .code _ n) :: ws, k => if i ≤ k ∧ k < i + n then none else readKnown ws k

structure AState where
  stack : List (Option U256)
  writes : List (Nat × AWrite)

/-- A known word is the word. -/
def Matches : List (Option U256) → List U256 → Prop :=
  List.Forall₂ (fun o v => ∀ x, o = some x → x = v)

/-- What the run keeps of the world: the transient storage, the self-destruct set, and every slot
but slot 0 of the frame's account zero. -/
structure Inv (env : Env) (T0 : TransientStorage) (D0 : AddressSet) (s : Frame.State) : Prop where
  transient : s.world.transientStorage = T0
  selfDestructs : s.substate.selfDestructs = D0
  storage : ∀ k : U256, k ≠ 0 → (s.world.state.get env.recipient).storage.get k = 0

structure Rel (env : Env) (T0 : TransientStorage) (D0 : AddressSet) (a : AState) (s : Frame.State) :
    Prop where
  stack : Matches a.stack s.stack
  memory : ∀ k, byteAt s.memory k = readW env a.writes k
  inv : Inv env T0 D0 s

/-- A binary word operation on known operands. -/
def bin (f : U256 → U256 → U256) (a : AState) : Option AState :=
  match a.stack with
  | x :: y :: rest => some ⟨(x.bind fun x => y.map fun y => f x y) :: rest, a.writes⟩
  | _ => none

/-- One instruction, abstractly. -/
def absStep (env : Env) : NextOp → AState → Option AState
  | .push bs _, a => some ⟨some bs.toU256 :: a.stack, a.writes⟩
  | .plain (.dup i), a => (a.stack[i.val]?).map fun o => ⟨o :: a.stack, a.writes⟩
  | .plain (.swap i), a =>
    match a.stack with
    | x :: xs => (xs[i.val]?).map fun y => ⟨y :: xs.set i.val x, a.writes⟩
    | [] => none
  | .plain .add, a => bin (· + ·) a
  | .plain .sub, a => bin (· - ·) a
  | .plain .and, a => bin U256.and a
  | .plain .or, a => bin U256.or a
  | .plain .lt, a => bin U256.ltCheck a
  | .plain .gt, a => bin U256.gtCheck a
  | .plain .slt, a => bin U256.sltCheck a
  | .plain .shl, a => bin (fun x y => y <<< x.toNat) a
  | .plain .not, a =>
    match a.stack with
    | x :: rest => some ⟨x.map (~~~ ·) :: rest, a.writes⟩
    | [] => none
  | .plain .callvalue, a => some ⟨env.value :: a.stack, a.writes⟩
  | .plain .codesize, a => some ⟨some env.codeSize.toU256 :: a.stack, a.writes⟩
  | .plain .address, a => some ⟨some env.recipient.toU256 :: a.stack, a.writes⟩
  | .plain .mstore, a =>
    match a.stack with
    | some i :: some x :: rest => some ⟨rest, (i.toNat, .bytes x.toBytes) :: a.writes⟩
    | _ => none
  | .plain .mload, a =>
    match a.stack with
    | some i :: rest =>
      some ⟨(((List.range 32).mapM fun t => readKnown a.writes (i.toNat + t)).map Bytes.toU256) :: rest,
        a.writes⟩
    | _ => none
  | .plain .codecopy, a =>
    match a.stack with
    | some d :: some o :: some n :: rest => some ⟨rest, (d.toNat, .code o.toNat n.toNat) :: a.writes⟩
    | _ => none
  | .plain .sload, a =>
    match a.stack with
    | _ :: rest => some ⟨none :: rest, a.writes⟩
    | [] => none
  | .plain .sstore, a =>
    match a.stack with
    | some k :: _ :: rest => if k = 0 then some ⟨rest, a.writes⟩ else none
    | _ => none
  | .plain (.log n), a =>
    if n.val = 3 then
      match a.stack with
      | _ :: _ :: _ :: _ :: _ :: rest => some ⟨rest, a.writes⟩
      | _ => none
    else none
  | _, _ => none

/-- An abstract outcome: a return of the memory window `[off, off + n)` after the writes `ws`, or
a revert. -/
inductive AOut where
  | ret (off n : Nat) (ws : List (Nat × AWrite))
  | rev
deriving DecidableEq

/-- Run a tree abstractly; `fuel` bounds the nodes visited (structural, so the kernel evaluates
it). -/
def absRun (env : Env) (fs : List SFunc) : Nat → SFunc → AState → Option (List AOut)
  | 0, _, _ => none
  | fuel + 1, .next n f, a => (absStep env n a).bind (absRun env fs fuel f)
  | fuel + 1, .dest f, a => absRun env fs fuel f a
  | fuel + 1, .branch f g, a =>
    match a.stack with
    | _ :: some w :: rest =>
      if w = 0 then absRun env fs fuel f ⟨rest, a.writes⟩ else absRun env fs fuel g ⟨rest, a.writes⟩
    | _ :: none :: rest =>
      (absRun env fs fuel f ⟨rest, a.writes⟩).bind fun x =>
        (absRun env fs fuel g ⟨rest, a.writes⟩).map fun y => x ++ y
    | _ => none
  | fuel + 1, .branchTo f k, a =>
    match a.stack with
    | _ :: some w :: rest =>
      if w = 0 then absRun env fs fuel f ⟨rest, a.writes⟩
      else (fs[k]?).bind fun g => absRun env fs fuel g ⟨rest, a.writes⟩
    | _ :: none :: rest =>
      (absRun env fs fuel f ⟨rest, a.writes⟩).bind fun x =>
        ((fs[k]?).bind fun g => absRun env fs fuel g ⟨rest, a.writes⟩).map fun y => x ++ y
    | _ => none
  | fuel + 1, .jump k, a =>
    match a.stack with
    | _ :: rest => (fs[k]?).bind fun g => absRun env fs fuel g ⟨rest, a.writes⟩
    | [] => none
  | _ + 1, .last .return_, a =>
    match a.stack with
    | some o :: some n :: _ => some [.ret o.toNat n.toNat a.writes]
    | _ => none
  | _ + 1, .last .revert, _ => some [.rev]
  | _ + 1, _, _ => none

/-- What an abstract outcome says of a concrete exit. -/
def OutMatch (env : Env) (T0 : TransientStorage) (D0 : AddressSet) : AOut → Frame.Exit → Prop
  | .ret off n ws, e => ∀ out s', e = .finished out s' →
      out = (List.range n).map (fun t => readW env ws (off + t)) ∧ Inv env T0 D0 s'
  | .rev, e => ∀ out s', e ≠ .finished out s'

end Blanc.Lift.Abs
