import Blanc.Lift.Transfer

/-!
# Lift certificates and their checker

A certificate is a list of entries, each a program counter, the abstract frame the code there
runs with, the number of words its function leaves when it returns, and the synthetic tree for
the code from that program counter. The trees are the synthetic program; `Cert.check` validates
all of them against the bytes in one decidable pass, and `Blanc/Lift/Sound.lean` turns a
successful check into the lifting theorem.

**Frames.** An abstract frame describes the operand-stack words above the current function's
base, top first. A word is a known constant, the current function's own return address (`ret`),
or unknown. Everything below the base belongs to callers and is never read: an instruction that
needs more words than the frame holds fails the check.

**Calls.** A `callNext k f` site jumps to entry `k` whose declared frame is a prefix of the
caller's frame. Wherever the callee's frame says `ret`, the caller's word must be one and the
same constant: the program counter of the continuation `f`. When the callee returns it leaves
exactly `rets` words, so the continuation runs with that many unknown words on top of the
caller's remaining frame.

**Decoding.** The checker does not re-encode instructions: it asks Jaune's decoder
(`ByteArray.getOp`) what is at each program counter. **Stack effects** come from Jaune's
instruction table through `nextShape` (`Blanc/Lift/Transfer.lean`), applied to the abstract
frame by `absShape`.

The checker is untrusted-input tolerant: any tree, frame or entry list that does not describe
the bytes is rejected, never believed.
-/

namespace Blanc.Lift

open Jaune

inductive AVal : Type
  | const : U256 → AVal
  | ret : AVal
  | unk : AVal
deriving DecidableEq

/-- One abstract word describes one concrete word, reading `.ret` as `ρ`. -/
def AVal.Matches (ρ : U256) : AVal → U256 → Prop
  | .const c, w => w = c
  | .ret, w => w = ρ
  | .unk, _ => True

/-- An abstract frame describes the words above the base, top first. -/
def FrameMatches (ρ : U256) (a : List AVal) (s : List U256) : Prop :=
  List.Forall₂ (AVal.Matches ρ) a s

structure Entry : Type where
  pc : Nat
  frame : List AVal
  rets : Nat

/-- The decoder reads the non-jump operation `n` at `pc`. -/
def nextAt (code : ByteArray) (pc : Nat) (n : NextOp) : Bool :=
  match code.getOp pc with
  | some (.next n') => decide (n' = n)
  | _ => false

/-- The decoder reads the halting operation `l` at `pc`. -/
def haltAt (code : ByteArray) (pc : Nat) (l : HaltOp) : Bool :=
  match code.getOp pc with
  | some (.halt l') => decide (l' = l)
  | _ => false

/-- The decoder reads the jump operation `j` at `pc`. -/
def jumpAt (code : ByteArray) (pc : Nat) (j : JumpOp) : Bool :=
  match code.getOp pc with
  | some (.jump j') => decide (j' = j)
  | _ => false

/-- The abstract effect of a shape on a frame. A shape that reads below the frame is rejected.
`EXCHANGE` is not accepted. -/
def absShape : Shape → List AVal → Option (List AVal)
  | .pops n push, a =>
    if n ≤ a.length then some ((if push then [.unk] else []) ++ a.drop n) else none
  | .shuffle (.dup i), a => a[i]?.map (· :: a)
  | .shuffle (.swap i), a => Jaune.List.swap a i
  | .shuffle (.exchange _ _), _ => none

/-- The word a folded instruction leaves on top when its operands are known constants: Jaune's
own word function (each row's `WordRow.binary f`, which computes `f top second`). Only these ten
instructions fold. -/
def foldConst : NextOp → List AVal → Option U256
  | .plain .add, .const x :: .const y :: _ => some (x + y)
  | .plain .mul, .const x :: .const y :: _ => some (x * y)
  | .plain .sub, .const x :: .const y :: _ => some (x - y)
  | .plain .div, .const x :: .const y :: _ => some (x / y)
  | .plain .lt, .const x :: .const y :: _ => some (U256.ltCheck x y)
  | .plain .gt, .const x :: .const y :: _ => some (U256.gtCheck x y)
  | .plain .eq, .const x :: .const y :: _ => some (U256.eqCheck x y)
  | .plain .and, .const x :: .const y :: _ => some (U256.and x y)
  | .plain .or, .const x :: .const y :: _ => some (U256.or x y)
  | .plain .iszero, .const x :: _ => some (U256.eqCheck x 0)
  | _, _ => none

/-- Replace the top word of a transferred frame by a folded constant. -/
def foldTop : Option U256 → List AVal → List AVal
  | some c, _ :: a => .const c :: a
  | _, a => a

/-- The abstract effect of one non-jump instruction on a frame. A push leaves its literal; a
folded instruction over constant operands leaves its constant result. -/
def absNext (n : NextOp) (frame : List AVal) : Option (List AVal) :=
  match n with
  | .push bs _ => some (.const bs.toU256 :: frame)
  | n => do
    let sh ← nextShape n
    let a' ← absShape sh frame
    pure (foldTop (foldConst n frame) a')

/-- A node may stand under `next` only if its step does not read the program counter: `PC` has
its own node, which records the pc it pushes. -/
def nextPcFree : NextOp → Bool
  | .plain .pc => false
  | _ => true

/-- A goto target's declared frame admits the current frame. -/
def gotoCompat : List AVal → List AVal → Bool
  | [], [] => true
  | _ :: a, .unk :: e => gotoCompat a e
  | .const c :: a, .const c' :: e => c == c' && gotoCompat a e
  | .ret :: a, .ret :: e => gotoCompat a e
  | _, _ => false

/-- A callee's declared frame admits the top of the caller's frame, with every `ret` position
holding the continuation address `t`. -/
def callCompat (t : U256) : List AVal → List AVal → Bool
  | _, [] => true
  | _ :: a, .unk :: e => callCompat t a e
  | .const c :: a, .const c' :: e => c == c' && callCompat t a e
  | .const c :: a, .ret :: e => c == t && callCompat t a e
  | _, _ => false

/-- What a `JUMPI` condition word decides: `some true` for a known nonzero constant, `some
false` for the constant zero, `none` when the word is unknown. A decided `JUMPI`'s dead side is
not checked: no execution reaches it. -/
def AVal.jumps? : AVal → Option Bool
  | .const w => some (w != 0)
  | _ => none

def checkNode (code : ByteArray) (es : List Entry) (m : Nat) :
    Nat → List AVal → SFunc → Bool
  | pc, a, .next n f =>
    nextAt code pc n && nextPcFree n &&
      match absNext n a with
      | some a' => checkNode code es m (pc + n.size) a' f
      | none => false
  | pc, _, .last l => haltAt code pc l
  | pc, a, .dest f => jumpAt code pc .jumpdest && checkNode code es m (pc + 1) a f
  | pc, a, .branch f g =>
    match a with
    | .const t :: v :: a' =>
      jumpAt code pc .jumpi &&
        (v.jumps? == some true || checkNode code es m (pc + 1) a' f) &&
        (v.jumps? == some false || checkNode code es m t.toNat a' g)
    | _ => false
  | pc, a, .branchTo f k =>
    match a, es[k]? with
    | .const t :: v :: a', some e =>
      jumpAt code pc .jumpi && e.pc == t.toNat &&
        e.rets == m && gotoCompat a' e.frame &&
        (v.jumps? == some true || checkNode code es m (pc + 1) a' f)
    | _, _ => false
  | pc, a, .jump k =>
    match a, es[k]? with
    | .const t :: a', some e =>
      jumpAt code pc .jump && e.pc == t.toNat && e.rets == m && gotoCompat a' e.frame
    | _, _ => false
  | pc, a, .callNext k f =>
    match a, f, es[k]? with
    | .const t :: a', .dest _, some e =>
      jumpAt code pc .jump && e.pc == t.toNat &&
        decide (e.frame.length ≤ a'.length) &&
        (match e.frame.findIdx? (· == .ret) with
         | some i =>
           match a'[i]? with
           | some (.const r) =>
             callCompat r a' e.frame &&
               checkNode code es m r.toNat
                 (List.replicate e.rets .unk ++ a'.drop e.frame.length) f
           | _ => false
         | none => callCompat 0 a' e.frame)
    | _, _, _ => false
  | pc, a, .ret =>
    match a with
    | .ret :: a' => jumpAt code pc .jump && a'.length == m
    | _ => false
  | pc, a, .pcAt p f =>
    nextAt code pc (.plain .pc) && p == pc &&
      checkNode code es m (pc + 1) (.const pc.toU256 :: a) f
  | pc, _, .undefined => (code.getOp pc).isNone

/-- A lift certificate: entry `0` is the frame's start at pc `0` with an empty frame, and every
entry's tree checks against the bytes. -/
abbrev Cert : Type := List (Entry × SFunc)

def Cert.entries (c : Cert) : List Entry := List.map Prod.fst c
def Cert.prog (c : Cert) : List SFunc := List.map Prod.snd c

def Cert.check (code : ByteArray) (c : Cert) : Bool :=
  (match c with
   | (e, _) :: _ => e.pc == 0 && e.frame == []
   | [] => false) &&
    c.all fun (e, f) => checkNode code c.entries e.rets e.pc e.frame f

/-- No node of this tree is a message operation: the frame's own steps cannot reach the call
machinery, the only part of the lift that needs `MessageStackLaw`. -/
def treeNoMessage : SFunc → Bool
  | .branch f g => treeNoMessage f && treeNoMessage g
  | .branchTo f _ => treeNoMessage f
  | .last _ => true
  | .next (.message _) _ => false
  | .next _ f => treeNoMessage f
  | .dest f => treeNoMessage f
  | .jump _ => true
  | .callNext _ f => treeNoMessage f
  | .ret => true
  | .pcAt _ f => treeNoMessage f
  | .undefined => true

/-- Every tree the program can jump to has no message node. -/
abbrev ProgNoMessage (fs : List SFunc) : Prop :=
  ∀ (j : Nat) (g : SFunc), fs[j]? = some g → treeNoMessage g = true

end Blanc.Lift
