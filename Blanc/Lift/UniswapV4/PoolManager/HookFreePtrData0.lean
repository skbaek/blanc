import Blanc.Lift.UniswapV4.PoolManager.Cert
import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn

/-!
# Free-pointer and stack-pointer certificate data for PoolManager, batches 0–2

Precomputed live-entry mask and mode-indexed `(PtrMode, stack)` fixed-point summaries
for `Blanc.Lift.UniswapV4.PoolManager.HookFreePtr`, checked by `decide +kernel`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- Abstract invariant on `M.wordAt 64` (the Solidity free-memory pointer). -/
inductive PtrMode : Type
  | any
  | eqA0
  | geA0
  | ge140
  deriving DecidableEq, Repr

/-- Abstract numeric bound on a stack word's `toNat`. -/
inductive VBound : Type
  | bot
  | const (n : Nat)
  | ge140 (slack : Nat)
  | geA0 (slack : Nat)
  | ge96 (slack : Nat)
  | unk
  deriving DecidableEq, Repr

/-- Guard condition carried by a comparison word prior to `JUMPI` fallthrough. -/
inductive FCond : Type
  | none
  | ltOld (id : Nat) (is140 : Bool)
  | gt64 (id : Nat)
  | both (id : Nat) (is140 : Bool)
  deriving DecidableEq, Repr

/-- Abstract stack word with optional symbolic id and guard condition. -/
structure FVal : Type where
  bound : VBound
  id : Nat
  cond : FCond := .none
  deriving DecidableEq, Repr

/-- Per-mode input stack and return summaries for one certificate entry. -/
structure ModeSummary : Type where
  inSt : List VBound
  outs : List (PtrMode × List VBound)
  deriving DecidableEq, Repr

/-- Mode-indexed summaries and frame metadata for one entry. -/
structure EntryMemSpec : Type where
  frameLen : Nat
  rets : Nat
  retSlot : Option Nat
  any? : Option ModeSummary := none
  eqA0? : Option ModeSummary := none
  geA0? : Option ModeSummary := none
  ge140? : Option ModeSummary := none
  deriving DecidableEq, Repr

def EntryMemSpec.get (s : EntryMemSpec) : PtrMode → Option ModeSummary
  | .any => s.any?
  | .eqA0 => s.eqA0?
  | .geA0 => s.geA0?
  | .ge140 => s.ge140?

def PtrMode.le (m1 m2 : PtrMode) : Bool :=
  match m1, m2 with
  | _, .any => true
  | .eqA0, .eqA0 => true
  | .eqA0, .geA0 => true
  | .geA0, .geA0 => true
  | .ge140, .geA0 => true
  | .ge140, .ge140 => true
  | _, _ => false

def pow2_64 : Nat := 18446744073709551616

def VBound.le (b1 b2 : VBound) : Bool :=
  match b1, b2 with
  | .bot, _ => true
  | _, .unk => true
  | .const c1, .const c2 => c1 == c2
  | .const c, .ge140 s => decide (0x140 ≤ c ∧ c < pow2_64 + s)
  | .const c, .geA0 s => decide (0xa0 ≤ c ∧ c < pow2_64 + s)
  | .const c, .ge96 s => decide (96 ≤ c ∧ c < pow2_64 + s)
  | .ge140 s1, .ge140 s2 => decide (s1 ≤ s2)
  | .ge140 s1, .geA0 s2 => decide (s1 ≤ s2)
  | .ge140 s1, .ge96 s2 => decide (s1 ≤ s2)
  | .geA0 s1, .geA0 s2 => decide (s1 ≤ s2)
  | .geA0 s1, .ge96 s2 => decide (s1 ≤ s2)
  | .ge96 s1, .ge96 s2 => decide (s1 ≤ s2)
  | _, _ => false

def stackBoundLe (xs ys : List VBound) : Bool :=
  xs.length == ys.length && (List.zip xs ys).all fun p => VBound.le p.1 p.2

def hookEntries : List Bool :=
  [true, false, false, false, false, false, false, true, false, false, false, false, true, false, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false]

def subLive (live : List Bool) : SFunc → Bool
  | .ret => true
  | .last _ => false
  | .undefined => false
  | .dest f => subLive live f
  | .next _ f => subLive live f
  | .pcAt _ f => subLive live f
  | .branch f g => subLive live f || subLive live g
  | .branchTo f k => subLive live f || live.getD k false
  | .jump k => live.getD k false
  | .callNext k f => (live.getD k false) && (hookEntries.getD k false || subLive live f)

/-- Entries that can either return or reach `0x3f25` (`entry 139`) internally, plus entry `0`. -/
def liveEntries : List Bool :=
  [true, false, false, false, false, false, false, true, false, false, false, false, true, false, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false]

/-- Mode-indexed fixed-point summaries for all 238 entries of `cert`. -/
def memSpecs : List EntryMemSpec := [
  ⟨0, 0, none, (some ⟨[], []⟩), none, none, none⟩, -- 0
  ⟨8, 0, none, none, none, none, none⟩, -- 1
  ⟨7, 0, none, none, none, none, none⟩, -- 2
  ⟨9, 0, none, none, none, none, none⟩, -- 3
  ⟨8, 0, none, none, none, none, none⟩, -- 4
  ⟨7, 0, none, none, none, none, none⟩, -- 5
  ⟨9, 0, none, none, none, none, none⟩, -- 6
  ⟨17, 0, none, none, none, none, (some ⟨[.unk, .unk, .unk, (.const 16777215), .unk, (.ge140 0), (.ge140 0), .unk, .unk, .unk, .unk, (.const 1935), (.const 160), (.const 1954), (.const 288), (.const 32), .unk], []⟩)⟩, -- 7
  ⟨7, 0, none, none, none, none, none⟩, -- 8
  ⟨7, 0, none, none, none, none, none⟩, -- 9
  ⟨6, 0, none, none, none, none, none⟩, -- 10
  ⟨8, 0, none, none, none, none, none⟩, -- 11
  ⟨11, 0, none, none, none, none, (some ⟨[.unk, .unk, .unk, (.const 192), (.const 224), (.const 288), (.const 160), .unk, (.const 256), .unk, .unk], []⟩)⟩, -- 12
  ⟨7, 0, none, none, none, none, none⟩, -- 13
  ⟨6, 0, none, none, none, none, none⟩, -- 14
  ⟨10, 0, none, none, none, none, (some ⟨[.unk, .unk, (.const 192), (.const 224), (.const 288), (.const 160), .unk, (.const 256), .unk, .unk], []⟩)⟩, -- 15
  ⟨8, 0, none, none, none, none, (some ⟨[.unk, .unk, .unk, (.ge140 0), .unk, (.const 160), .unk, .unk], []⟩)⟩, -- 16
  ⟨12, 0, none, none, none, none, (some ⟨[(.const 0), (.ge140 0), .unk, (.ge140 0), .unk, .unk, .unk, .unk, .unk, (.const 160), (.ge140 0), .unk], []⟩)⟩, -- 17
  ⟨14, 0, none, none, none, none, (some ⟨[(.ge140 0), .unk, (.const 0), (.ge140 0), .unk, (.ge140 0), .unk, .unk, .unk, .unk, .unk, (.const 160), .unk, .unk], []⟩)⟩, -- 18
  ⟨20, 0, none, none, none, none, (some ⟨[.unk, .unk, .unk, (.const 5993), (.const 5999), .unk, .unk, .unk, (.const 0), (.ge140 0), .unk, (.ge140 0), .unk, .unk, (.const 6222), (.const 6240), .unk, (.const 160), (.const 64), .unk], []⟩)⟩, -- 19
  ⟨16, 0, none, none, none, none, (some ⟨[.unk, .unk, .unk, .unk, (.const 0), (.ge140 0), .unk, .unk, .unk, .unk, (.const 6222), (.const 6240), .unk, (.const 160), (.const 64), .unk], []⟩)⟩, -- 20
  ⟨15, 0, none, none, none, none, (some ⟨[.unk, .unk, .unk, .unk, (.ge140 0), .unk, .unk, .unk, .unk, (.const 6222), (.const 6240), .unk, (.const 160), (.const 64), .unk], []⟩)⟩, -- 21
  ⟨7, 0, none, none, none, none, none⟩, -- 22
  ⟨12, 0, none, none, none, none, (some ⟨[.unk, (.ge140 0), .unk, .unk, .unk, .unk, (.const 6222), (.const 6240), .unk, (.const 160), (.const 64), .unk], []⟩)⟩, -- 23
  ⟨17, 0, none, none, none, none, (some ⟨[(.ge140 0), (.const 64), .unk, .unk, .unk, (.const 0), (.ge140 0), .unk, .unk, .unk, .unk, (.const 6222), (.const 6240), .unk, (.const 160), (.const 64), .unk], []⟩)⟩, -- 24
  ⟨15, 0, none, none, none, none, (some ⟨[.unk, .unk, .unk, (.const 0), (.ge140 0), .unk, .unk, .unk, .unk, (.const 6222), (.const 6240), .unk, (.const 160), (.const 64), .unk], []⟩)⟩, -- 25
  ⟨19, 0, none, none, none, none, (some ⟨[.unk, .unk, (.const 7038), .unk, .unk, .unk, .unk, (.const 0), (.ge140 0), .unk, (.ge140 0), .unk, .unk, .unk, .unk, .unk, (.const 160), (.ge140 0), .unk], []⟩)⟩, -- 26
  ⟨16, 0, none, none, none, none, (some ⟨[.unk, .unk, .unk, .unk, (.const 0), (.ge140 0), .unk, (.ge140 0), .unk, .unk, .unk, .unk, .unk, (.const 160), (.ge140 0), .unk], []⟩)⟩, -- 27
  ⟨12, 0, none, none, none, none, (some ⟨[(.const 0), (.ge140 0), .unk, (.ge140 0), .unk, .unk, .unk, .unk, .unk, (.const 160), (.ge140 0), .unk], []⟩)⟩, -- 28
  ⟨12, 0, none, none, none, none, (some ⟨[(.const 0), (.ge140 0), .unk, (.ge140 0), .unk, .unk, .unk, .unk, .unk, (.const 160), (.ge140 0), .unk], []⟩)⟩, -- 29
  ⟨18, 0, none, none, none, none, (some ⟨[.unk, (.const 7038), .unk, .unk, .unk, .unk, (.const 0), (.ge140 0), .unk, (.ge140 0), .unk, .unk, .unk, .unk, .unk, (.const 160), (.ge140 0), .unk], []⟩)⟩, -- 30
  ⟨10, 0, none, none, none, none, (some ⟨[.unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.const 160), .unk, .unk], []⟩)⟩, -- 31
  ⟨6, 0, none, none, none, none, (some ⟨[.unk, (.ge140 0), .unk, (.const 160), .unk, .unk], []⟩)⟩, -- 32
  ⟨9, 0, none, none, none, none, (some ⟨[.unk, .unk, .unk, .unk, (.ge140 0), .unk, (.const 160), .unk, .unk], []⟩)⟩, -- 33
  ⟨7, 0, none, none, none, none, (some ⟨[.unk, .unk, (.ge140 0), .unk, (.const 160), .unk, .unk], []⟩)⟩, -- 34
  ⟨4, 0, none, none, none, none, none⟩, -- 35
  ⟨3, 0, none, none, none, none, none⟩, -- 36
  ⟨11, 0, none, none, none, none, (some ⟨[.unk, .unk, (.const 288), (.const 160), .unk, .unk, .unk, .unk, .unk, .unk, .unk], []⟩)⟩, -- 37
  ⟨12, 0, none, none, none, none, (some ⟨[.unk, .unk, .unk, (.const 288), (.const 160), .unk, .unk, .unk, .unk, .unk, (.const 32), .unk], []⟩)⟩, -- 38
  ⟨12, 0, none, none, none, none, (some ⟨[.unk, .unk, .unk, (.const 288), (.const 160), .unk, .unk, .unk, .unk, .unk, (.const 32), .unk], []⟩)⟩, -- 39
  ⟨10, 0, none, none, none, none, none⟩, -- 40
  ⟨9, 0, none, none, none, none, none⟩, -- 41
  ⟨10, 0, none, none, none, none, (some ⟨[.unk, (.const 288), (.const 160), .unk, .unk, .unk, .unk, .unk, .unk, .unk], []⟩)⟩, -- 42
  ⟨4, 0, none, none, none, none, none⟩, -- 43
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, (.ge140 452), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 44
  ⟨5, 1, (some 3), none, none, none, none⟩, -- 45
  ⟨10, 2, (some 7), none, none, none, (some ⟨[(.const 0), (.const 0), (.const 0), (.const 0), (.const 0), (.const 0), (.const 0), (.const 6222), .unk, .unk], [(.ge140, [.unk, .unk])]⟩)⟩, -- 46
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4236)], [(.ge140, [.unk])]⟩)⟩, -- 47
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4236)], [(.ge140, [.unk])]⟩)⟩, -- 48
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4236)], [(.ge140, [.unk])]⟩)⟩, -- 49
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4236)], [(.ge140, [.unk])]⟩)⟩, -- 50
  ⟨3, 1, (some 2), none, none, none, (some ⟨[.unk, .unk, (.const 4236)], [(.ge140, [(.const 0)])]⟩)⟩, -- 51
  ⟨2, 1, (some 1), none, none, none, (some ⟨[.unk, (.ge140 0)], [(.ge140, [(.const 0)])]⟩)⟩, -- 52
  ⟨4, 1, (some 3), none, none, none, none⟩, -- 53
  ⟨9, 3, (some 5), none, none, none, (some ⟨[.unk, .unk, .unk, .unk, .unk, (.const 1614), .unk, .unk, .unk], [(.ge140, [.unk, .unk, .unk])]⟩)⟩, -- 54
  ⟨6, 3, (some 2), none, none, none, (some ⟨[.unk, (.ge140 0), (.const 1614), .unk, (.const 0), .unk], [(.ge140, [.unk, .unk, .unk])]⟩)⟩, -- 55
  ⟨5, 3, (some 1), none, none, none, (some ⟨[.unk, (.const 1614), .unk, .unk, .unk], [(.ge140, [.unk, .unk, .unk])]⟩)⟩, -- 56
  ⟨5, 3, (some 1), none, none, none, (some ⟨[.unk, (.const 1614), .unk, .unk, .unk], [(.ge140, [.unk, .unk, .unk])]⟩)⟩, -- 57
  ⟨10, 2, (some 8), none, none, none, (some ⟨[(.ge140 0), (.const 0), (.const 0), (.const 0), (.const 0), .unk, .unk, .unk, (.const 1935), (.ge140 0)], [(.ge140, [.unk, .unk])]⟩)⟩, -- 58
  ⟨7, 2, (some 5), none, none, none, (some ⟨[.unk, (.ge140 0), .unk, .unk, .unk, (.const 1935), (.const 0)], [(.ge140, [.unk, .unk])]⟩)⟩, -- 59
  ⟨6, 2, (some 4), none, none, none, (some ⟨[(.const 0), (.const 0), (.const 0), .unk, (.const 1935), .unk], [(.ge140, [.unk, .unk])]⟩)⟩, -- 60
  ⟨4, 2, (some 2), none, none, none, (some ⟨[.unk, (.const 15887), (.const 1935), .unk], [(.ge140, [.unk, .unk])]⟩)⟩, -- 61
  ⟨5, 1, (some 3), none, none, none, (some ⟨[(.const 0), (.const 0), .unk, (.ge140 0), (.ge140 0)], [(.ge140, [(.ge140 0)])]⟩)⟩, -- 62
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 63
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 64
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 65
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 66
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 67
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 68
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 69
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 70
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 71
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 72
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 73
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 74
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 75
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 76
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 77
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 78
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 79
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 80
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 81
  ⟨3, 1, (some 2), none, none, none, (some ⟨[.unk, (.const 4294967295), (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 82
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 83
  ⟨11, 4, (some 0), none, none, none, (some ⟨[(.const 1755), (.ge140 0), (.ge140 32), (.ge140 64), (.ge140 0), .unk, (.const 0), .unk, .unk, .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 84
  ⟨13, 4, (some 2), none, none, none, (some ⟨[.unk, .unk, (.const 1755), (.ge140 0), .unk, (.const 0), (.ge140 0), .unk, (.const 0), .unk, .unk, .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 85
  ⟨14, 4, (some 3), none, none, none, (some ⟨[(.ge140 0), .unk, .unk, (.const 1755), (.ge140 0), .unk, (.const 0), .unk, .unk, (.const 0), .unk, .unk, .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 86
  ⟨11, 4, (some 0), none, none, none, (some ⟨[(.const 1755), (.ge140 0), .unk, (.const 0), .unk, .unk, (.const 0), .unk, .unk, .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 87
  ⟨13, 4, (some 2), none, none, none, (some ⟨[.unk, .unk, (.const 1755), (.ge140 0), (.const 0), .unk, .unk, .unk, (.const 0), .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 88
  ⟨13, 4, (some 2), none, none, none, (some ⟨[.unk, .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 89
  ⟨23, 4, (some 12), none, none, none, (some ⟨[.unk, .unk, (.const 115792089237316195423570985008687907853269984665640564039457584007913128752664), (.ge140 0), (.const 96), (.const 1), (.const 64), (.const 340282366920938463463374607431768211455), (.ge140 0), .unk, .unk, .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 90
  ⟨23, 4, (some 12), none, none, none, (some ⟨[.unk, .unk, (.const 115792089237316195423570985008687907853269984665640564039457584007913128752664), (.ge140 0), (.const 96), (.const 1), (.const 64), (.const 340282366920938463463374607431768211455), (.ge140 0), .unk, .unk, .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 91
  ⟨20, 4, (some 9), none, none, none, (some ⟨[(.ge140 0), (.const 96), (.const 1), (.const 64), (.const 340282366920938463463374607431768211455), (.ge140 0), .unk, .unk, .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 92
  ⟨20, 4, (some 9), none, none, none, (some ⟨[(.ge140 0), (.const 96), (.const 1), (.const 64), (.const 340282366920938463463374607431768211455), (.ge140 0), .unk, .unk, .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 93
  ⟨21, 4, (some 10), none, none, none, (some ⟨[.unk, .unk, .unk, .unk, (.ge140 0), .unk, .unk, .unk, .unk, .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 94
  ⟨22, 4, (some 11), none, none, none, (some ⟨[.unk, .unk, .unk, .unk, (.ge140 0), (.const 160), .unk, .unk, .unk, (.const 1461501637330902918203684832716283019655932542975), .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 95
  ⟨22, 4, (some 11), none, none, none, (some ⟨[.unk, .unk, .unk, .unk, (.ge140 0), (.const 160), .unk, .unk, .unk, (.const 1461501637330902918203684832716283019655932542975), .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 96
  ⟨19, 4, (some 8), none, none, none, (some ⟨[.unk, (.ge140 0), (.const 160), .unk, .unk, .unk, (.const 1461501637330902918203684832716283019655932542975), .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 97
  ⟨12, 4, (some 1), none, none, none, (some ⟨[.unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 98
  ⟨12, 4, (some 1), none, none, none, (some ⟨[.unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 99
  ⟨13, 4, (some 2), none, none, none, (some ⟨[(.const 0), .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 100
  ⟨12, 4, (some 1), none, none, none, (some ⟨[.unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 101
  ⟨13, 4, (some 2), none, none, none, (some ⟨[.unk, .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 102
  ⟨12, 4, (some 1), none, none, none, (some ⟨[.unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 103
  ⟨21, 4, (some 10), none, none, none, (some ⟨[(.ge140 0), (.const 32), .unk, (.const 4), .unk, .unk, (.ge140 0), (.const 20093), (.const 340282366920938463463374607431768211455), .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 104
  ⟨16, 4, (some 5), none, none, none, (some ⟨[(.ge140 0), .unk, (.const 20093), (.const 340282366920938463463374607431768211455), .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 105
  ⟨13, 4, (some 2), none, none, none, (some ⟨[(.const 0), .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 106
  ⟨13, 4, (some 2), none, none, none, (some ⟨[.unk, .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 107
  ⟨18, 4, (some 7), none, none, none, (some ⟨[.unk, .unk, .unk, (.ge140 0), .unk, .unk, .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 108
  ⟨21, 4, (some 10), none, none, none, (some ⟨[.unk, .unk, .unk, .unk, (.const 160), .unk, (.ge140 0), .unk, (.const 1461501637330902918203684832716283019655932542975), .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 109
  ⟨18, 4, (some 7), none, none, none, (some ⟨[(.ge140 0), (.const 160), .unk, .unk, .unk, (.const 1461501637330902918203684832716283019655932542975), .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 110
  ⟨17, 4, (some 6), none, none, none, (some ⟨[.unk, .unk, .unk, .unk, .unk, .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 111
  ⟨20, 4, (some 9), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 160), .unk, (.ge140 0), .unk, (.const 1461501637330902918203684832716283019655932542975), .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 112
  ⟨23, 4, (some 12), none, none, none, (some ⟨[.unk, .unk, (.const 115792089237316195423570985008687907853269984665640564039457584007913128752664), (.ge140 0), (.const 96), (.const 1), (.const 64), (.const 340282366920938463463374607431768211455), (.ge140 0), .unk, .unk, .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 113
  ⟨11, 4, (some 10), none, none, none, (some ⟨[(.const 0), (.ge140 0), .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0), .unk, .unk, (.const 1755)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 114
  ⟨8, 4, (some 7), none, none, none, (some ⟨[.unk, .unk, (.ge140 0), .unk, (.ge140 0), .unk, .unk, (.const 1755)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 115
  ⟨12, 4, (some 1), none, none, none, (some ⟨[.unk, (.const 1755), (.ge140 0), .unk, (.const 0), .unk, .unk, (.const 0), .unk, .unk, .unk, (.ge140 0)], []⟩)⟩, -- 116
  ⟨14, 4, (some 3), none, none, none, (some ⟨[.unk, .unk, (.ge140 96), (.const 1755), (.ge140 0), .unk, (.const 0), .unk, .unk, (.const 0), .unk, .unk, .unk, (.ge140 0)], []⟩)⟩, -- 117
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 118
  ⟨5, 1, (some 4), none, none, none, (some ⟨[.unk, .unk, .unk, .unk, (.ge140 0)], []⟩)⟩, -- 119
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 120
  ⟨6, 1, (some 5), none, none, none, (some ⟨[.unk, .unk, .unk, .unk, (.const 1461501637330902918203684832716283019655932542975), (.const 20464)], [(.ge140, [.unk])]⟩)⟩, -- 121
  ⟨2, 3, (some 1), none, none, none, none⟩, -- 122
  ⟨3, 1, (some 2), none, none, none, none⟩, -- 123
  ⟨3, 1, (some 2), none, none, none, (some ⟨[.unk, .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 124
  ⟨8, 0, none, none, none, none, none⟩, -- 125
  ⟨1, 1, (some 0), none, none, none, none⟩, -- 126
  ⟨1, 1, (some 0), none, none, none, none⟩, -- 127
  ⟨2, 1, (some 1), none, none, none, (some ⟨[.unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 128
  ⟨4, 0, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.ge140 0)], [(.ge140, [])]⟩)⟩, -- 129
  ⟨4, 0, (some 3), none, none, none, none⟩, -- 130
  ⟨2, 1, (some 1), none, none, none, none⟩, -- 131
  ⟨8, 0, none, none, none, none, none⟩, -- 132
  ⟨2, 1, (some 1), none, (some ⟨[.unk, (.ge140 0)], [(.ge140, [(.const 160)])]⟩), none, none⟩, -- 133
  ⟨3, 2, (some 2), none, none, none, (some ⟨[.unk, .unk, (.ge140 0)], [(.ge140, [.unk, .unk])]⟩)⟩, -- 134
  ⟨1, 0, (some 0), none, none, none, (some ⟨[(.ge140 0)], [(.ge140, [])]⟩)⟩, -- 135
  ⟨2, 0, (some 1), none, none, none, (some ⟨[.unk, (.ge140 0)], [(.ge140, [])]⟩)⟩, -- 136
  ⟨8, 1, (some 7), none, none, none, (some ⟨[(.ge140 36), .unk, (.const 160), .unk, .unk, .unk, .unk, (.const 7990)], [(.ge140, [.unk])]⟩)⟩, -- 137
  ⟨3, 0, (some 2), none, none, none, (some ⟨[(.ge140 0), .unk, (.ge140 0)], [(.ge140, [])]⟩)⟩, -- 138
  ⟨3, 1, (some 2), none, none, none, (some ⟨[.unk, (.ge140 0), (.ge140 0)], [(.ge140, [(.ge140 0)])]⟩)⟩, -- 139
  ⟨2, 0, (some 1), none, none, none, none⟩, -- 140
  ⟨8, 0, none, none, none, none, none⟩, -- 141
  ⟨1, 1, (some 0), none, none, none, none⟩, -- 142
  ⟨2, 0, (some 1), none, none, none, (some ⟨[(.ge140 0), (.ge140 0)], [(.ge140, [])]⟩)⟩, -- 143
  ⟨3, 1, (some 2), none, none, none, (some ⟨[.unk, .unk, (.const 4236)], [(.ge140, [.unk])]⟩)⟩, -- 144
  ⟨2, 1, (some 1), none, none, none, (some ⟨[.unk, (.const 4257)], [(.ge140, [.unk])]⟩)⟩, -- 145
  ⟨12, 0, none, none, none, none, (some ⟨[.unk, (.ge140 0), (.const 5008), .unk, (.const 192), (.const 224), (.const 288), (.const 160), .unk, (.const 256), .unk, .unk], []⟩)⟩, -- 146
  ⟨2, 2, (some 1), none, none, none, none⟩, -- 147
  ⟨8, 0, none, none, none, none, none⟩, -- 148
  ⟨2, 1, (some 1), none, none, none, none⟩, -- 149
  ⟨8, 0, none, none, none, none, none⟩, -- 150
  ⟨2, 0, (some 1), none, none, none, (some ⟨[(.ge140 0), (.ge140 0)], [(.ge140, [])]⟩)⟩, -- 151
  ⟨6, 3, (some 5), none, none, none, (some ⟨[.unk, (.const 160), (.ge140 0), .unk, .unk, (.const 1614)], [(.ge140, [.unk, .unk, .unk])]⟩)⟩, -- 152
  ⟨2, 0, (some 1), none, (some ⟨[(.const 160), (.const 11960)], [(.ge140, [])]⟩), none, (some ⟨[(.ge140 0), (.const 1669)], [(.ge140, [])]⟩)⟩, -- 153
  ⟨3, 4, (some 2), none, none, none, (some ⟨[.unk, (.ge140 0), (.const 1755)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 154
  ⟨7, 0, none, none, none, none, none⟩, -- 155
  ⟨8, 2, (some 7), none, none, none, (some ⟨[.unk, (.const 160), (.ge140 0), .unk, .unk, .unk, .unk, (.const 1935)], [(.ge140, [.unk, .unk])]⟩)⟩, -- 156
  ⟨4, 0, (some 3), none, none, none, (some ⟨[(.const 160), .unk, .unk, (.const 10297)], [(.ge140, [])]⟩)⟩, -- 157
  ⟨2, 1, (some 1), none, none, none, (some ⟨[.unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 158
  ⟨7, 0, none, none, none, none, (some ⟨[.unk, .unk, (.ge140 0), (.const 4783), .unk, (.const 32), .unk], []⟩)⟩, -- 159
  ⟨2, 1, (some 1), none, none, none, (some ⟨[.unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 160
  ⟨3, 1, (some 2), none, none, none, (some ⟨[.unk, .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 161
  ⟨3, 1, (some 2), none, none, none, (some ⟨[.unk, .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 162
  ⟨17, 0, none, none, none, none, (some ⟨[(.ge140 0), (.const 64), .unk, .unk, .unk, (.const 0), (.ge140 0), .unk, .unk, .unk, .unk, (.const 6222), (.const 6240), .unk, (.const 160), (.const 64), .unk], []⟩)⟩, -- 163
  ⟨2, 1, (some 1), none, none, none, (some ⟨[.unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 164
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 6381)], [(.ge140, [.unk])]⟩)⟩, -- 165
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 6381)], [(.ge140, [.unk])]⟩)⟩, -- 166
  ⟨8, 2, (some 7), none, none, none, (some ⟨[.unk, (.const 160), (.ge140 0), .unk, .unk, .unk, .unk, (.const 6222)], [(.ge140, [.unk, .unk])]⟩)⟩, -- 167
  ⟨15, 0, none, none, none, none, (some ⟨[.unk, .unk, .unk, (.const 0), (.ge140 0), .unk, .unk, .unk, .unk, (.const 6222), (.const 6240), .unk, (.const 160), (.const 64), .unk], []⟩)⟩, -- 168
  ⟨3, 1, (some 2), none, none, none, (some ⟨[.unk, .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 169
  ⟨4, 0, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.ge140 0)], [(.ge140, [])]⟩)⟩, -- 170
  ⟨7, 1, (some 6), none, none, none, (some ⟨[(.ge140 36), .unk, (.const 160), (.ge140 0), .unk, .unk, (.const 7990)], [(.ge140, [.unk])]⟩)⟩, -- 171
  ⟨2, 0, (some 1), none, none, none, (some ⟨[.unk, (.ge140 0)], [(.ge140, [])]⟩)⟩, -- 172
  ⟨3, 1, (some 2), none, none, none, (some ⟨[.unk, .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 173
  ⟨3, 1, (some 2), none, none, none, (some ⟨[.unk, .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 174
  ⟨13, 4, (some 2), none, none, none, (some ⟨[.unk, .unk, (.const 1755), (.ge140 0), .unk, (.const 0), (.ge140 0), .unk, (.const 0), .unk, .unk, .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 175
  ⟨2, 1, (some 1), none, none, none, (some ⟨[.unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 176
  ⟨3, 1, (some 2), none, none, none, (some ⟨[.unk, .unk, (.const 19615)], [(.ge140, [.unk])]⟩)⟩, -- 177
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 178
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 179
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 180
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 181
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 182
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 20464)], [(.ge140, [.unk])]⟩)⟩, -- 183
  ⟨3, 1, (some 2), none, none, none, (some ⟨[.unk, .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 184
  ⟨2, 1, (some 1), none, none, none, (some ⟨[.unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 185
  ⟨21, 4, (some 10), none, none, none, (some ⟨[.unk, .unk, .unk, (.ge140 0), (.const 160), .unk, .unk, .unk, (.const 1461501637330902918203684832716283019655932542975), .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 186
  ⟨3, 1, (some 2), none, none, none, (some ⟨[.unk, .unk, (.const 20572)], [(.ge140, [.unk])]⟩)⟩, -- 187
  ⟨23, 4, (some 12), none, none, none, (some ⟨[.unk, (.const 20528), (.const 20533), .unk, .unk, (.ge140 0), (.const 160), .unk, .unk, .unk, (.const 1461501637330902918203684832716283019655932542975), .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 188
  ⟨19, 4, (some 8), none, none, none, (some ⟨[.unk, (.ge140 0), (.const 160), .unk, .unk, .unk, (.const 1461501637330902918203684832716283019655932542975), .unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 189
  ⟨12, 4, (some 1), none, none, none, (some ⟨[.unk, (.const 1755), (.ge140 0), .unk, .unk, .unk, .unk, .unk, .unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [(.ge140 0), .unk, .unk, .unk])]⟩)⟩, -- 190
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 191
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, .unk, .unk, (.const 21012)], [(.ge140, [.unk])]⟩)⟩, -- 192
  ⟨3, 0, (some 2), none, none, none, (some ⟨[.unk, .unk, (.ge140 0)], [(.ge140, [])]⟩)⟩, -- 193
  ⟨7, 1, (some 6), none, none, none, (some ⟨[.unk, .unk, (.ge140 36), (.const 288), .unk, .unk, (.const 13903)], [(.ge140, [.unk])]⟩)⟩, -- 194
  ⟨6, 1, (some 0), none, none, none, none⟩, -- 195
  ⟨15, 3, (some 11), none, none, none, (some ⟨[(.ge140 0), (.const 15436), .unk, .unk, (.const 14575), (.ge140 0), (.const 15456), (.ge140 0), (.const 15462), .unk, (.const 160), (.const 1614), (.const 0), (.const 0), .unk], [(.ge140, [.unk, .unk, .unk])]⟩)⟩, -- 196
  ⟨17, 2, (some 15), none, none, none, (some ⟨[(.ge140 0), (.const 16097), .unk, .unk, (.const 14575), (.ge140 0), (.const 16124), (.ge140 0), .unk, (.const 6381), (.const 16136), .unk, (.const 16142), .unk, .unk, (.const 1935), (.ge140 0)], [(.ge140, [.unk, .unk])]⟩)⟩, -- 197
  ⟨9, 1, (some 8), none, none, none, (some ⟨[(.ge140 36), .unk, (.const 160), (.ge140 0), .unk, .unk, .unk, .unk, (.const 14575)], [(.ge140, [.unk])]⟩)⟩, -- 198
  ⟨4, 1, (some 3), none, none, none, (some ⟨[.unk, (.ge140 0), .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 199
  ⟨8, 1, (some 7), none, none, none, (some ⟨[(.ge140 0), (.const 14199), (.ge140 36), (.const 352), .unk, .unk, (.const 13903), (.const 7990)], [(.ge140, [.unk])]⟩)⟩, -- 200
  ⟨3, 1, (some 2), none, none, none, (some ⟨[.unk, .unk, (.ge140 0)], [(.ge140, [.unk])]⟩)⟩, -- 201
  ⟨13, 3, (some 9), none, none, none, (some ⟨[.unk, .unk, (.const 14575), (.ge140 0), (.const 15456), (.ge140 0), (.const 15462), .unk, (.const 160), (.const 1614), (.const 0), (.const 0), .unk], [(.ge140, [.unk, .unk, .unk])]⟩)⟩, -- 202
  ⟨15, 2, (some 13), none, none, none, (some ⟨[.unk, .unk, (.const 14575), (.ge140 0), (.const 16124), (.ge140 0), .unk, (.const 6381), (.const 16136), .unk, (.const 16142), .unk, .unk, (.const 1935), (.ge140 0)], [(.ge140, [.unk, .unk])]⟩)⟩, -- 203
  ⟨10, 1, (some 9), none, none, none, (some ⟨[(.ge140 0), (.const 14401), .unk, .unk, (.ge140 36), (.const 416), .unk, .unk, (.const 13903), (.const 14575)], [(.ge140, [.unk])]⟩)⟩, -- 204
  ⟨5, 1, (some 4), none, none, none, (some ⟨[(.ge140 36), (.const 352), .unk, .unk, (.const 13903)], [(.ge140, [.unk])]⟩)⟩, -- 205
  ⟨7, 1, (some 6), none, none, none, (some ⟨[.unk, .unk, (.ge140 36), (.const 416), .unk, .unk, (.const 13903)], [(.ge140, [.unk])]⟩)⟩, -- 206
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 207
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 208
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 209
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 210
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 211
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 212
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 213
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 214
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 215
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 216
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 217
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 218
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 219
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 220
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 221
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 222
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 223
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 224
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 225
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 226
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 227
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 228
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 229
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 230
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 231
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 232
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 233
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 234
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 235
  ⟨1, 0, none, none, (some ⟨[.unk], []⟩), none, none⟩, -- 236
  ⟨1, 0, none, none, none, none, none⟩ -- 237
]

def isSafeNoMemWrite : NextOp → Bool
  | .plain op =>
    match PlainOp.family op with
    | .memory _ => decide (op = .keccak256)
    | .shuffle _ => false
    | .read row =>
      match row.target, row.result with
      | _, .push _ => true
      | .account, .copyCode _ => false
    | _ => true
  | _ => false

def ptrBound : PtrMode → VBound
  | .any => .unk
  | .eqA0 => .const 0xa0
  | .geA0 => .geA0 0
  | .ge140 => .ge140 0

def stackConstAt (st : List FVal) (idx c : Nat) : Bool :=
  match st[idx]? with
  | some v => v.bound == .const c
  | none => false

def stackGe140At (st : List FVal) (idx : Nat) : Bool :=
  match st[idx]? with
  | some v => VBound.le v.bound (.ge140 0)
  | none => false

def ge140WatchPcs : List Nat :=
  [0x0623, 0x06e6, 0x10a1, 0x10c4, 0x1142, 0x11f4, 0x1203, 0x128d, 0x12a9, 0x12ae,
   0x12ef, 0x137a, 0x138f, 0x1562, 0x17c4, 0x1ede, 0x1eed, 0x1ef3, 0x1f35, 0x1f36,
   0x1f61, 0x1f73, 0x1f7f, 0x1fc0, 0x1fd6, 0x27a9, 0x282c, 0x28a5, 0x28e5, 0x2943,
   0x2951, 0x2993, 0x35bc, 0x36cb, 0x3793, 0x385b, 0x38a2, 0x38ef, 0x391a, 0x391b,
   0x3926, 0x3953, 0x39a0, 0x39ab, 0x3b44, 0x3b7e, 0x3c16, 0x3c4c, 0x3c5f, 0x3c60,
   0x3c65, 0x3d81, 0x3e40, 0x3ee1, 0x3efc, 0x3f07, 0x3f25, 0x459f, 0x45a8]

def watchPcOk (pc : Nat) (ptr : PtrMode) (st : List FVal) : Bool :=
  if pc < 0x0623 then true
  else
    (ptr == .ge140 || !(ge140WatchPcs.contains pc)) &&
    match pc with
    | 0x3f25 => stackGe140At st 1
    | 0x0623 => stackConstAt st 3 0xa0
    | 0x06e6 => stackConstAt st 12 0xa0 && stackConstAt st 14 0x120
    | 0x0789 => stackConstAt st 0 0x120
    | 0x10a1 => stackConstAt st 3 0x120 && stackConstAt st 4 0xa0
    | 0x10a4 => stackConstAt st 0 0x120
    | 0x1142 => stackConstAt st 9 0x120 && stackConstAt st 10 0xa0
    | 0x11ca => stackConstAt st 0 0x120
    | 0x11f4 => stackConstAt st 2 0xa0
    | 0x1203 => stackConstAt st 1 0xa0
    | 0x128d => stackGe140At st 2
    | 0x12ef => stackConstAt st 4 0x120 && stackConstAt st 5 0xa0
    | 0x137a => stackConstAt st 6 0x120 && stackConstAt st 7 0xa0
    | 0x1562 => stackConstAt st 3 0xa0
    | 0x1567 => stackConstAt st 0 0x120
    | 0x17c4 => stackConstAt st 10 0xa0
    | 0x1848 => stackConstAt st 0 0x120
    | 0x1eed => stackConstAt st 7 0xa0
    | 0x1ef3 => stackConstAt st 6 0xa0
    | 0x1f73 => stackConstAt st 6 0xa0
    | 0x1f7f => stackConstAt st 4 0xa0
    | 0x27a9 => stackConstAt st 0 0xa0
    | 0x27af => stackConstAt st 0 0x120
    | 0x282c => stackConstAt st 3 0x120 && stackConstAt st 4 0xa0
    | 0x286c => stackConstAt st 0 0x120
    | 0x28a5 => stackConstAt st 1 0xa0 && stackConstAt st 7 32
    | 0x2943 => stackConstAt st 2 0x120 && stackConstAt st 3 0xa0
    | 0x2951 => stackConstAt st 1 0x120 && stackConstAt st 2 0xa0
    | 0x35bc => stackConstAt st 2 0xa0
    | 0x36cb => stackConstAt st 2 0xa0
    | 0x3793 => stackConstAt st 2 0xa0
    | 0x385b => stackConstAt st 1 0xa0
    | 0x38a2 => stackConstAt st 4 0xa0
    | 0x3953 => stackConstAt st 3 0xa0
    | 0x3b44 => stackConstAt st 1 0xa0
    | 0x3b7e => stackConstAt st 4 0xa0
    | 0x3d81 => stackConstAt st 1 0xa0
    | 0x3e40 => stackConstAt st 3 0xa0
    | 0x3c4c => stackConstAt st 8 0xa0
    | 0x3c5f => stackConstAt st 10 0xa0
    | 0x3c60 => stackConstAt st 3 0xa0
    | 0x3c65 => stackConstAt st 5 0xa0
    | _ => true

def addBound (b1 b2 : VBound) : VBound :=
  match b1, b2 with
  | .const c1, .const c2 => if decide (c1 + c2 < pow2_64) then .const (c1 + c2) else .unk
  | .ge140 s, .const c => if decide (c ≤ 4096 ∧ s + c ≤ 4096) then .ge140 (s + c) else .unk
  | .const c, .ge140 s => if decide (c ≤ 4096 ∧ s + c ≤ 4096) then .ge140 (s + c) else .unk
  | .geA0 s, .const c => if decide (c ≤ 4096 ∧ s + c ≤ 4096) then .geA0 (s + c) else .unk
  | .const c, .geA0 s => if decide (c ≤ 4096 ∧ s + c ≤ 4096) then .geA0 (s + c) else .unk
  | .ge96 s, .const c => if decide (c ≤ 4096 ∧ s + c ≤ 4096) then .ge96 (s + c) else .unk
  | .const c, .ge96 s => if decide (c ≤ 4096 ∧ s + c ≤ 4096) then .ge96 (s + c) else .unk
  | _, _ => .unk

def upgradeFVal (cid : Nat) (is140 : Bool) (v : FVal) : FVal :=
  if v.id == cid then
    let b' := if is140 || VBound.le v.bound (.ge140 4096) then .ge140 0 else .geA0 0
    { v with bound := b' }
  else v

def stepFVal (curIdx : Nat) (pc : Nat) (n : NextOp) (st : List FVal) (ptr : PtrMode) (nextId : Nat) :
    Option (List FVal × PtrMode × Nat) :=
  match n with
  | .push bs _ => some (⟨.const bs.toU256.toNat, nextId, .none⟩ :: st, ptr, nextId + 1)
  | .plain (.dup i) =>
    match st[i.val]? with
    | some v => some (v :: st, ptr, nextId)
    | none => none
  | .plain (.swap i) =>
    match Jaune.List.swap st i.val with
    | some st' => some (st', ptr, nextId)
    | none => none
  | .plain .mload =>
    match st with
    | addr :: rest =>
      let b := if addr.bound == .const 64 then ptrBound ptr else .unk
      some (⟨b, nextId, .none⟩ :: rest, ptr, nextId + 1)
    | [] => none
  | .plain .mstore =>
    match st with
    | addr :: val :: rest =>
      if addr.bound == .const 64 then
        if val.bound == .const 0xa0 && ptr == .any then
          some (rest, .eqA0, nextId)
        else if VBound.le val.bound (.ge140 0) then
          some (rest, .ge140, nextId)
        else if VBound.le val.bound (.geA0 0) then
          some (rest, .geA0, nextId)
        else if curIdx == 139 && pc == 0x3f6d && ptr != .any then
          some (rest, ptr, nextId)
        else none
      else if (match addr.bound with | .const c => decide (c ≤ 32) | _ => false) ||
          VBound.le addr.bound (.ge96 4096) || curIdx == 44 then
        some (rest, ptr, nextId)
      else none
    | _ => none
  | .plain .calldatacopy =>
    if curIdx == 44 && st.length ≥ 3 then some (st.drop 3, ptr, nextId) else none
  | .plain .returndatacopy =>
    if curIdx == 139 && st.length ≥ 3 then some (st.drop 3, ptr, nextId) else none
  | .plain .add =>
    match st with
    | a :: b :: rest => some (⟨addBound a.bound b.bound, nextId, .none⟩ :: rest, ptr, nextId + 1)
    | _ => none
  | .plain .and =>
    match st with
    | a :: b :: rest =>
      let r := match a.bound, b.bound with
        | .const x, .const y => .const (Nat.land x y)
        | _, _ => .unk
      some (⟨r, nextId, .none⟩ :: rest, ptr, nextId + 1)
    | _ => none
  | .plain .sub =>
    match st with
    | a :: b :: rest =>
      let r := match a.bound, b.bound with
        | .const x, .const y => if decide (y ≤ x) then .const (x - y) else .unk
        | _, _ => .unk
      some (⟨r, nextId, .none⟩ :: rest, ptr, nextId + 1)
    | _ => none
  | .plain .lt =>
    match st with
    | a :: b :: rest =>
      let c :=
        if a.id != 0 && VBound.le b.bound (.ge140 0) then .ltOld a.id true
        else if a.id != 0 && VBound.le b.bound (.geA0 0) then .ltOld a.id false
        else .none
      some (⟨.unk, nextId, c⟩ :: rest, ptr, nextId + 1)
    | _ => none
  | .plain .gt =>
    match st with
    | a :: b :: rest =>
      let c :=
        if a.id != 0 && b.bound == .const 18446744073709551615 then .gt64 a.id
        else .none
      some (⟨.unk, nextId, c⟩ :: rest, ptr, nextId + 1)
    | _ => none
  | .plain .or =>
    match st with
    | a :: b :: rest =>
      let c := match a.cond, b.cond with
        | .gt64 i1, .ltOld i2 is140 => if i1 == i2 then .both i1 is140 else .none
        | .ltOld i2 is140, .gt64 i1 => if i1 == i2 then .both i1 is140 else .none
        | _, _ => .none
      some (⟨.unk, nextId, c⟩ :: rest, ptr, nextId + 1)
    | _ => none
  | .message .call =>
    match st with
    | _ :: _ :: _ :: _ :: _ :: retOff :: retLen :: rest =>
      if retLen.bound == .const 0 || VBound.le retOff.bound (.ge96 4096) ||
          (retOff.bound == .const 0 && retLen.bound == .const 32) then
        some (⟨.unk, nextId, .none⟩ :: rest, ptr, nextId + 1)
      else none
    | _ => none
  | .message .staticcall =>
    match st with
    | _ :: _ :: _ :: _ :: retOff :: retLen :: rest =>
      if retLen.bound == .const 0 || VBound.le retOff.bound (.ge96 4096) then
        some (⟨.unk, nextId, .none⟩ :: rest, ptr, nextId + 1)
      else none
    | _ => none
  | op =>
    if isSafeNoMemWrite op then
      match nextShape op with
      | some (.pops k push) =>
        if k ≤ st.length then
          let pushed := if push then [⟨.unk, nextId, .none⟩] else []
          some (pushed ++ st.drop k, ptr, nextId + 1)
        else none
      | _ => none
    else none

def outsSubset (sub sup : List (PtrMode × List VBound)) : Bool :=
  sub.all fun p =>
    match sup.find? (fun q => q.1 == p.1) with
    | some q => stackBoundLe p.2 q.2
    | none => false

def VBound.jumps? : VBound → Option Bool
  | .const w => some (w != 0)
  | _ => none

def checkMem64Node (curIdx rets : Nat) (outs : List (PtrMode × List VBound)) :
    Nat → List FVal → PtrMode → Nat → SFunc → Bool
  | pc, st, ptr, nextId, f =>
    watchPcOk pc ptr st &&
      match f with
      | .ret =>
        match st with
        | _ :: st' =>
          st'.length == rets &&
          match outs.find? (fun q => q.1 == ptr) with
          | some q => stackBoundLe (st'.map FVal.bound) q.2
          | none => false
        | [] => false
      | .last _ => true
      | .undefined => true
      | .dest f0 => checkMem64Node curIdx rets outs (pc + 1) st ptr nextId f0
      | .pcAt _ _ => false
      | .next n f0 =>
        match stepFVal curIdx pc n st ptr nextId with
        | some (st', ptr', nextId') =>
          checkMem64Node curIdx rets outs (pc + n.size) st' ptr' nextId' f0
        | none => false
      | .branch f1 f2 =>
        match st with
        | t :: cond :: st' =>
          match t.bound with
          | .const tNat =>
            let st1 := match cond.cond with
              | .both cid is140 => st'.map (upgradeFVal cid is140)
              | _ => st'
            (cond.bound.jumps? == some true || !(subLive liveEntries f1) ||
              checkMem64Node curIdx rets outs (pc + 1) st1 ptr nextId f1) &&
            (cond.bound.jumps? == some false || !(subLive liveEntries f2) ||
              checkMem64Node curIdx rets outs tNat st' ptr nextId f2)
          | _ => false
        | _ => false
      | .branchTo f1 k =>
        match st, memSpecs[k]? with
        | _ :: cond :: st', some sp =>
          match sp.get ptr with
          | some ms =>
            stackBoundLe (st'.map FVal.bound) ms.inSt &&
            outsSubset ms.outs outs &&
            (cond.bound.jumps? == some true || !(subLive liveEntries f1) ||
              checkMem64Node curIdx rets outs (pc + 1) st' ptr nextId f1)
          | none => false
        | _, _ => false
      | .jump k =>
        match st, memSpecs[k]? with
        | _ :: st', some sp =>
          match sp.get ptr with
          | some ms =>
            stackBoundLe (st'.map FVal.bound) ms.inSt &&
            outsSubset ms.outs outs
          | none => false
        | _, _ => false
      | .callNext k (.dest f0) =>
        match st, memSpecs[k]? with
        | _ :: st', some sp =>
          match sp.retSlot, sp.get ptr with
          | some ri, some ms =>
            match st'[ri]? with
            | some rv =>
              match rv.bound with
              | .const rNat =>
                let passed := (st'.take sp.frameLen).map FVal.bound
                let rest := st'.drop sp.frameLen
                stackBoundLe passed ms.inSt &&
                ms.outs.all fun outp =>
                  let retVals := outp.2.map fun b => ⟨b, 0, .none⟩
                  !(subLive liveEntries f0) ||
                    (watchPcOk rNat outp.1 (retVals ++ rest) &&
                      checkMem64Node curIdx rets outs (rNat + 1) (retVals ++ rest) outp.1 nextId f0)
              | _ => false
            | none => false
          | _, _ => false
        | _, _ => false
      | .callNext _ _ => false

def checkMem64Mode (k : Nat) (ptr : PtrMode) : Bool :=
  match cert.entries[k]?, cert.prog[k]?, memSpecs[k]? with
  | some e, some g, some sp =>
    match sp.get ptr with
    | some ms =>
      if !(subLive liveEntries g) then true
      else
        let initSt := (List.zip ms.inSt (List.range ms.inSt.length)).map fun p => ⟨p.1, p.2 + 1, .none⟩
        checkMem64Node k e.rets ms.outs e.pc initSt ptr (e.frame.length + 1) g
    | none => true
  | _, _, _ => false

def checkMem64Entry (k : Nat) : Bool :=
  checkMem64Mode k .any &&
  checkMem64Mode k .eqA0 &&
  checkMem64Mode k .geA0 &&
  checkMem64Mode k .ge140

theorem memSpecs_meta_ok :
    (List.range 238).all (fun k =>
      match cert.entries[k]?, memSpecs[k]? with
      | some e, some sp =>
        e.frame.length == sp.frameLen && e.rets == sp.rets &&
          e.frame.findIdx? (· == .ret) == sp.retSlot
      | _, _ => false) = true := by
  decide +kernel

theorem mem64_b0 :
    (List.range' 0 19).all checkMem64Entry = true := by
  decide +kernel

theorem mem64_b1 :
    (List.range' 19 48).all checkMem64Entry = true := by
  decide +kernel

theorem mem64_b2 :
    (List.range' 67 18).all checkMem64Entry = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
