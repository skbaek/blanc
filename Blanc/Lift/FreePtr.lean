import Blanc.Lift.FreePtr.BndInterval
import Blanc.Lift.Check

/-!
# A free-pointer checker over lifted certificates (contract-neutral)

An abstract interpretation of a lifted certificate (`Blanc/Lift/Check.lean`) that tracks, per
frame word, a symbol, interval and order facts about the symbols, and the symbol of the
free-pointer word `memory.wordAt 0x40`. `fpCert c ann` checks one annotation per certificate
entry (`Ann`: the state the entry is entered in and its function's return summary); the
annotations come from the untrusted producer `scripts/lift/fp_annot.py`, and the kernel decides
`fpCert`. Every `MLOAD` whose address may be `0x40` must see a good pointer
(`0x80 ≤ p ≤ 2 ^ 256 - 2 ^ 32`).

This is the design of the earlier `Blanc/Lift/FreePtr.lean` on Blanc `main`, restated over the
landed Jaune's frame vocabulary (`NextOp`, `AVal.const U256`, `HaltOp`; stack effects from
`nextShape`), and restricted to a **subset of memory writers**: `MSTORE`, `RETURNDATACOPY`,
`CODECOPY`, `CALL` and `STATICCALL`. Every other memory writer (`MSTORE8`, `CALLDATACOPY`,
`MCOPY`, `EXTCODECOPY`) and every other message operation (`CALLCODE`, `DELEGATECALL`,
`CREATE`, `CREATE2`) is rejected, so its memory effect never needs a soundness argument.

Return data: after `CALL` or `STATICCALL` the return-data buffer holds fewer than `memCap` bytes
(`Fact.rdsLe`, read by `RETURNDATASIZE`); the earlier design had the `CALL` rule only.
-/

namespace Blanc.Lift.FreePtr

open Jaune

/-- Every window an executed instruction touches ends at or below `memCap` when the frame's
memory potential is below `2 ^ 256` (the meaning of the `touched` facts). -/
def memCap : Nat := 2 ^ 160

/-- A fact about symbols (meaning: `FreePtr.Fact.Holds`, F3). -/
inductive Fact : Type
  /-- `lo ≤ s ≤ hi` as natural numbers. -/
  | bnd (s lo hi : Nat)
  /-- `s ≤ t`. -/
  | le (s t : Nat)
  /-- `s < t`. -/
  | lt (s t : Nat)
  /-- `r = LT(x, y)` (Jaune's `ltCheck`, top `x`). -/
  | ltr (r x y : Nat)
  /-- `r = ISZERO(s)`. -/
  | isz (r s : Nat)
  /-- `r = OR(x, y)`. -/
  | orr (r x y : Nat)
  /-- The current return-data buffer has at most `h` bytes (no symbols; meaning in the frame
  relation, not in `Fact.Holds`). -/
  | rdsLe (h : Nat)
deriving DecidableEq

def Fact.syms : Fact → List Nat
  | .bnd s _ _ => [s]
  | .le s t => [s, t]
  | .lt s t => [s, t]
  | .ltr r x y => [r, x, y]
  | .isz r s => [r, s]
  | .orr r x y => [r, x, y]
  | .rdsLe _ => []

def Fact.rename (m : Nat → Nat) : Fact → Fact
  | .bnd s lo hi => .bnd (m s) lo hi
  | .le s t => .le (m s) (m t)
  | .lt s t => .lt (m s) (m t)
  | .ltr r x y => .ltr (m r) (m x) (m y)
  | .isz r s => .isz (m r) (m s)
  | .orr r x y => .orr (m r) (m x) (m y)
  | .rdsLe h => .rdsLe h

/-- An abstract frame state: a symbol per frame word (top first), facts, and the symbol of the
free-pointer word `memWord 0x40` (`none`: not known, before the prologue or after a write the
checker cannot place). -/
structure FSt : Type where
  kv : List Nat
  facts : List Fact
  fp : Option Nat
deriving DecidableEq

/-- Entry `k`'s annotation: the state it is entered in, and its function's return summary
(`ret.kv` is the returned words; loop heads share their function's summary). -/
structure Ann : Type where
  entry : FSt
  ret : FSt
deriving DecidableEq

def FSt.init : FSt := ⟨[], [], none⟩

def maxW : Nat := 2 ^ 256 - 1

/-- The free-pointer bound every read must meet. -/
def fpLo : Nat := 0x80
def fpCap : Nat := 2 ^ 256 - 2 ^ 32

/-- Project a fact to its `bnd` bounds, for the shared interval reading. -/
def bndProj : Fact → Option (Nat × Nat × Nat)
  | .bnd s lo hi => some (s, lo, hi)
  | _ => none

/-- Project a fact to its order content (`lt` is strict, `le` is not), for the
shared interval reading. -/
def ordProj : Fact → Option (Bool × Nat × Nat)
  | .lt a b => some (true, a, b)
  | .le a b => some (false, a, b)
  | _ => none

/-- The bounds the `bnd` facts give a symbol: the shared `bnd` fold. -/
def bndOf (fs : List Fact) (s : Nat) : Nat × Nat :=
  BndInterval.bndOfG bndProj maxW fs s

/-- `bndOf`, refined once through the order facts: the shared `bnd2` fold. -/
def bnd2 (fs : List Fact) (s : Nat) : Nat × Nat :=
  BndInterval.bnd2G bndProj ordProj maxW fs s

def lo (fs : List Fact) (s : Nat) : Nat := (bnd2 fs s).1
def hi (fs : List Fact) (s : Nat) : Nat := (bnd2 fs s).2

def entails (fs : List Fact) : Fact → Bool
  | .bnd s l h => decide (l ≤ lo fs s) && decide (hi fs s ≤ h)
  | .lt s t => fs.contains (.lt s t) || decide (hi fs s < lo fs t)
  | .le s t => fs.contains (.le s t) || fs.contains (.lt s t) || decide (hi fs s ≤ lo fs t)
  | f => fs.contains f

def constOf (fs : List Fact) (s : Nat) : Option Nat :=
  if lo fs s = hi fs s then some (lo fs s) else none

/-- The symbol is a good free-pointer value. -/
def good (fs : List Fact) (s : Nat) : Bool := decide (fpLo ≤ lo fs s) && decide (hi fs s ≤ fpCap)

/-- A write of `len` bytes (at most `lenHi`) at symbol `a` misses the free-pointer word. -/
def apartW (fs : List Fact) (a lenHi : Nat) : Bool :=
  decide (hi fs a + lenHi ≤ 0x40) || decide (0x60 ≤ lo fs a)

/-- An `MLOAD` at symbol `a` cannot read the free-pointer word's offset. -/
def not64 (fs : List Fact) (a : Nat) : Bool := decide (64 < lo fs a) || decide (hi fs a < 64)

def freshSym (kv : List Nat) (fs : List Fact) (fp : Option Nat) : Nat :=
  (kv ++ fp.toList ++ fs.flatMap Fact.syms).foldr max 0 + 1

def live (kv : List Nat) (fp : Option Nat) (f : Fact) : Bool :=
  f.syms.all fun s => kv.contains s || fp == some s

/-- A comparison-result fact (`isz`, `ltr`, `orr`). -/
def Fact.isCmp : Fact → Bool
  | .isz .. => true
  | .ltr .. => true
  | .orr .. => true
  | _ => false

/-- A comparison fact is live when its result is, or all its operands are. -/
def cmpLive (alive : List Nat) : Fact → Bool
  | .isz r s => alive.contains r || alive.contains s
  | .ltr r x y => alive.contains r || (alive.contains x && alive.contains y)
  | .orr r x y => alive.contains r || (alive.contains x && alive.contains y)
  | _ => false

/-- One closure round: the symbols of live comparison facts become alive. -/
def growLive (fs : List Fact) (alive : List Nat) : List Nat :=
  alive ++ fs.flatMap fun f => if f.isCmp && cmpLive alive f then f.syms else []

/-- Keep the facts live in `kv`/`fp`, closed three times through comparison facts (decision
`ns-r1-domain`: a live result keeps its operands alive, live operands keep the result). -/
def closeLive (kv : List Nat) (fp : Option Nat) (fs : List Fact) : List Fact :=
  let a3 := growLive fs (growLive fs (growLive fs (fp.toList ++ kv)))
  fs.filter fun f => if f.isCmp then cmpLive a3 f else f.syms.all a3.contains

/-- The facts about the fresh result `r` of `n` over the input symbols `xs` (top first). -/
def opFacts (fs : List Fact) (n : NextOp) (xs : List Nat) (r : Nat) : List Fact :=
  match n, xs with
  | .plain .add, x :: y :: _ =>
    if hi fs x + hi fs y ≤ maxW then
      [.bnd r (lo fs x + lo fs y) (hi fs x + hi fs y), .le x r, .le y r]
    else []
  | .plain .sub, x :: y :: _ =>
    if hi fs y ≤ lo fs x then [.bnd r (lo fs x - hi fs y) (hi fs x - lo fs y), .le r x] else []
  | .plain .mul, x :: y :: _ =>
    if hi fs x * hi fs y ≤ maxW then [.bnd r (lo fs x * lo fs y) (hi fs x * hi fs y)] else []
  | .plain .div, x :: y :: _ =>
    if 1 ≤ lo fs y then [.bnd r (lo fs x / hi fs y) (hi fs x / lo fs y)] else [.bnd r 0 (hi fs x)]
  | .plain .and, x :: y :: _ => [.bnd r 0 (min (hi fs x) (hi fs y))]
  | .plain .or, x :: y :: _ => [.orr r x y]
  | .plain .shr, _ :: y :: _ => [.bnd r 0 (hi fs y)]
  | .plain .lt, x :: y :: _ => [.ltr r x y, .bnd r 0 1]
  | .plain .gt, x :: y :: _ => [.ltr r y x, .bnd r 0 1]
  | .plain .iszero, x :: _ => [.isz r x, .bnd r 0 1]
  | .plain .eq, _ => [.bnd r 0 1]
  | _, _ => []

/-- The bound a touched window `[a, a + len)` gives after the step (memory potential, F2):
`a + len ≤ memCap`, also for every symbol below `a` by an `le` fact. -/
def touched (fs : List Fact) (a : Nat) (len : Nat) : List Fact :=
  (a :: (fs.filterMap fun f => match f with
    | .le t a' => if a' = a then some t else none
    | _ => none)).map fun t => .bnd t 0 (memCap - len)

/-- The memory effect of `n` over its input symbols `xs`: the new free-pointer symbol (the
result `r` if `n` is the free-pointer `MLOAD`), the potential facts; `none` rejects (a read
that may hit offset `0x40` while the pointer is not known to be good, or a memory writer or
message operation outside the subset). -/
def memEff (fs : List Fact) (fp : Option Nat) (n : NextOp) (xs : List Nat) :
    Option (Option Nat × List Fact) :=
  match n, xs with
  | .plain .mload, a :: _ =>
    if not64 fs a then some (fp, touched fs a 32)
    else match fp with
      | some s => if good fs s then some (fp, touched fs a 32) else none
      | none => none
  | .plain .mstore, a :: v :: _ =>
    if constOf fs a = some 64 then some (if good fs v then some v else none, touched fs a 32)
    else some (if apartW fs a 32 then fp else none, touched fs a 32)
  | .plain .codecopy, d :: _ :: l :: _ =>
    some (if hi fs l = 0 || apartW fs d (hi fs l) then fp else none,
      if 1 ≤ lo fs l then touched fs d (lo fs l) else [])
  | .plain .returndatacopy, d :: _ :: l :: _ =>
    some (if hi fs l = 0 || apartW fs d (hi fs l) then fp else none,
      if 1 ≤ lo fs l then touched fs d (lo fs l) else [])
  | .message .call, _ :: _ :: _ :: _ :: _ :: o :: l :: _ =>
    some (if hi fs l = 0 || apartW fs o (hi fs l) then fp else none, [])
  | .message .staticcall, _ :: _ :: _ :: _ :: o :: l :: _ =>
    some (if hi fs l = 0 || apartW fs o (hi fs l) then fp else none, [])
  | .plain .mload, _ => none
  | .plain .mstore, _ => none
  | .plain .codecopy, _ => none
  | .plain .returndatacopy, _ => none
  | .plain .mstore8, _ => none
  | .plain .calldatacopy, _ => none
  | .plain .mcopy, _ => none
  | .plain .extcodecopy, _ => none
  | .message _, _ => none
  | .dupn _, _ => none
  | .swapn _, _ => none
  | .exchange _, _ => none
  | _, _ => some (fp, [])

def Fact.isRds : Fact → Bool
  | .rdsLe _ => true
  | _ => false

/-- The return-data bound the facts record, if any. -/
def rdsOf (fs : List Fact) : Option Nat :=
  fs.findSome? fun f => match f with
    | .rdsLe h => some h
    | _ => none

/-- What `RETURNDATASIZE` learns about its result `r`. -/
def rdsEff (fs : List Fact) (n : NextOp) (r : Nat) : List Fact :=
  match n, rdsOf fs with
  | .plain .returndatasize, some h => [.bnd r 0 h]
  | _, _ => []

/-- The return-data facts after `n`: a `CALL` or `STATICCALL` leaves return data below `2 ^ 160`
(under the memory potential); any other message operation forgets the bound; other
instructions keep the buffer. -/
def rdsKeep (n : NextOp) (fs : List Fact) : List Fact :=
  match n with
  | .message .call => .rdsLe (memCap - 1) :: fs.filter (! ·.isRds)
  | .message .staticcall => .rdsLe (memCap - 1) :: fs.filter (! ·.isRds)
  | .message _ => fs.filter (! ·.isRds)
  | _ => fs

/-- A stack shape (`nextShape`) applied to the frame's symbols, `r` naming the pushed word. -/
def kvShape (r : Nat) : Shape → List Nat → Option (List Nat)
  | .pops n push, kv => if n ≤ kv.length then some ((if push then [r] else []) ++ kv.drop n) else none
  | .shuffle (.dup i), kv => kv[i]?.map (· :: kv)
  | .shuffle (.swap i), kv => Jaune.List.swap kv i
  | .shuffle (.exchange _ _), _ => none

/-- Upper bounds on storage values, indexed by exact keys. The soundness theorem requires
each bound at each node of the executing frame. The empty table needs no storage premise. -/
abbrev StorageBounds := List (Nat × Nat)

/-- A storage read can use a bound only when its key is known exactly. -/
def storageEff (bounds : StorageBounds) (fs : List Fact) (n : NextOp) (kv : List Nat)
    (r : Nat) : List Fact :=
  match n, kv with
  | .plain .sload, x :: _ =>
    match constOf fs x with
    | some k => match bounds.lookup k with
      | some h => [.bnd r 0 h]
      | none => []
    | none => []
  | _, _ => []

/-- One non-jump instruction on the abstract state; `none` rejects. -/
def fstep (n : NextOp) (σ : FSt) (bounds : StorageBounds := []) : Option FSt :=
  match n with
  | .push bs _ =>
    let r := freshSym σ.kv σ.facts σ.fp
    let c := bs.toU256.toNat
    some ⟨r :: σ.kv, .bnd r c c :: σ.facts, σ.fp⟩
  | n => do
    let sh ← nextShape n
    let r := freshSym σ.kv σ.facts σ.fp
    let (fp', gas) ← memEff σ.facts σ.fp n σ.kv
    -- the free-pointer `MLOAD` names its result by the pointer's own symbol
    let r' := match n, σ.kv with
      | .plain .mload, a :: _ => if constOf σ.facts a = some 64 then fp'.getD r else r
      | _, _ => r
    let kv' ← kvShape r' sh σ.kv
    some ⟨kv', closeLive kv' fp'
      (opFacts σ.facts n σ.kv r ++ rdsEff σ.facts n r ++
        storageEff bounds σ.facts n σ.kv r ++ gas ++ rdsKeep n σ.facts), fp'⟩

/-- The facts a `JUMPI` on condition symbol `c` learns on its zero / nonzero arm (three rounds
through `isz`, `ltr`, `orr`). -/
def learn1 (fs : List Fact) (z : List Nat) (nz : List Nat) : List Fact :=
  fs.flatMap fun f => match f with
    | .isz r s => if z.contains r then [.bnd s 1 maxW] else if nz.contains r then [.bnd s 0 0]
        else []
    | .ltr r x y =>
      if z.contains r then [.le y x, .bnd y 0 (hi fs x), .bnd x (lo fs y) maxW]
      else if nz.contains r then [.lt x y, .bnd x 0 (hi fs y - 1), .bnd y (lo fs x + 1) maxW]
      else []
    | .orr r x y => if z.contains r then [.bnd x 0 0, .bnd y 0 0] else []
    | _ => []

def zeros (fs : List Fact) : List Nat :=
  fs.filterMap fun f => match f with
    | .bnd s _ 0 => some s
    | _ => none

def ones (fs : List Fact) : List Nat :=
  fs.filterMap fun f => match f with
    | .bnd s 1 _ => some s
    | _ => none

def refineFacts (fs : List Fact) (c : Nat) (zero : Bool) : List Fact :=
  let f1 := (if zero then [Fact.bnd c 0 0] else [Fact.bnd c 1 maxW]) ++ fs
  let r1 := learn1 f1 (if zero then [c] else []) (if zero then [] else [c])
  let f2 := r1 ++ f1
  let r2 := learn1 f2 (zeros r1) (ones r1)
  let f3 := r2 ++ f2
  let r3 := learn1 f3 (zeros r2) (ones r2)
  r3 ++ f3

def refine (σ : FSt) (c : Nat) (kv : List Nat) (zero : Bool) : FSt :=
  ⟨kv, closeLive kv σ.fp (refineFacts σ.facts c zero), σ.fp⟩

def popped (σ : FSt) (kv : List Nat) : FSt := ⟨kv, closeLive kv σ.fp σ.facts, σ.fp⟩

/-- The incoming symbol an annotation symbol names. -/
def symMap (A : FSt) (σ : FSt) (a : Nat) : Nat :=
  if A.fp = some a then σ.fp.getD 0 else ((A.kv.zip σ.kv).lookup a).getD 0

/-- The incoming state satisfies the annotation. -/
def compat (σ A : FSt) : Bool :=
  σ.kv.length == A.kv.length &&
    (A.kv.zip σ.kv).all (fun p => symMap A σ p.1 == p.2) &&
    (match A.fp with
     | none => true
     | some a => σ.fp.isSome && (A.kv.all fun b => b != a)) &&
    A.facts.all (fun f => entails σ.facts (f.rename (symMap A σ)))

/-- The state a call continuation resumes in: the callee's return summary, renamed to fresh
symbols above the caller's, over the caller's words below the callee's frame. -/
def resume (σ : FSt) (below : List Nat) (R : FSt) : FSt :=
  let base := freshSym σ.kv σ.facts σ.fp
  let m := fun s => base + s
  let kv := R.kv.map m ++ below
  let fp := R.fp.map m
  ⟨kv, closeLive kv fp ((R.facts.map (Fact.rename m) ++ σ.facts).filter (! ·.isRds)), fp⟩

/-- The free-pointer walk over one tree, under the current function's return summary `R`. -/
def fpNode (bounds : StorageBounds) (es : List Entry) (ann : List Ann) (R : FSt) :
    List AVal → FSt → SFunc → Bool
  | a, σ, .next n f =>
    match absNext n a, fstep n σ bounds with
    | some a', some σ' => fpNode bounds es ann R a' σ' f
    | _, _ => false
  | _, _, .last _ => true
  | a, σ, .dest f => fpNode bounds es ann R a σ f
  | a, σ, .branch f g =>
    match a, σ.kv with
    | _ :: _ :: a', _ :: c :: kv =>
      fpNode bounds es ann R a' (refine σ c kv true) f && fpNode bounds es ann R a' (refine σ c kv false) g
    | _, _ => false
  | a, σ, .branchTo f k =>
    match a, σ.kv, es[k]?, ann[k]? with
    | _ :: _ :: a', _ :: c :: kv, some e, some A =>
      gotoCompat a' e.frame &&
        fpNode bounds es ann R a' (refine σ c kv true) f && compat (refine σ c kv false) A.entry &&
        A.ret == R
    | _, _, _, _ => false
  | a, σ, .jump k =>
    match a, σ.kv, es[k]?, ann[k]? with
    | _ :: a', _ :: kv, some e, some A =>
      gotoCompat a' e.frame && compat (popped σ kv) A.entry && A.ret == R
    | _, _, _, _ => false
  | a, σ, .callNext k f =>
    match a, σ.kv, es[k]?, ann[k]? with
    | .const _ :: a', _ :: kv, some e, some A =>
      compat (popped σ (kv.take e.frame.length)) A.entry &&
        decide (A.ret.kv.length = e.rets) &&
        match e.frame.findIdx? (· == .ret) with
        | some i =>
          match a'[i]? with
          | some (.const _) =>
            fpNode bounds es ann R (List.replicate e.rets .unk ++ a'.drop e.frame.length)
              (resume σ (kv.drop e.frame.length) A.ret) f
          | _ => false
        | none => true
    | _, _, _, _ => false
  | a, σ, .ret =>
    match a, σ.kv with
    | .ret :: _, _ :: kv => compat (popped σ kv) R
    | _, _ => false
  | _, _, .pcAt _ _ => false
  | _, _, .undefined => true

/-- The free-pointer check of a whole certificate. -/
def fpCert (c : Cert) (ann : List Ann) (bounds : StorageBounds := []) : Bool :=
  ann.length == c.length && (ann[0]?.map Ann.entry) == some FSt.init &&
    (c.zip ann).all fun p => fpNode bounds c.entries ann p.2.ret p.1.1.frame p.2.entry p.1.2

/-- Toy store: `PUSH 0x80; PUSH 0x40; MSTORE` (value `0x80` at the free-pointer
word), followed by `PUSH 0x40; MLOAD`. -/
def toyStore : SFunc :=
  .next (.push [0x80] (by decide))
    (.next (.push [0x40] (by decide))
      (.next (.plain .mstore)
        (.next (.push [0x40] (by decide))
          (.next (.plain .mload) (.last .stop)))))

/-- Toy store writing `0x20` instead: below the free-pointer bound. -/
def toyStoreBad : SFunc :=
  .next (.push [0x20] (by decide))
    (.next (.push [0x40] (by decide))
      (.next (.plain .mstore)
        (.next (.push [0x40] (by decide))
          (.next (.plain .mload) (.last .stop)))))

example : fpNode [] [] [] FSt.init [] FSt.init toyStore = true := by decide +kernel

example : fpNode [] [] [] FSt.init [] FSt.init toyStoreBad = false := by decide +kernel

end Blanc.Lift.FreePtr
