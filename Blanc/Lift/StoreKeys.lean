import Blanc.Lift.Store
import Blanc.Lift.SpinePrefixRun
import Blanc.Lift.WordBits

/-!
# Symbolic store keys: a checked abstract interpretation of lifted trees

Attributes every `SSTORE` and `TSTORE` a lifted frame executes to a key shape, loops included,
without walking the trees by hand. A *symbolic word* (`SVal`) is unknown, a constant, a fixed
ghost word `B` plus a constant (`base`), a constant mask of a word (`andc`), or the Keccak hash
of two 32-byte words plus a constant (`hash`, Solidity's mapping slot). The abstract state
(`KState`) describes the top of the operand stack and the two scratch words at memory offsets
`0x00` and `0x20`.

`checkK` runs one tree from an abstract state; `entriesK` checks every annotated entry from its
annotation, which is the loop invariant of every jump target (a back edge to a loop header
included) and the precondition of every callee. Both are decided by kernel evaluation over a
certificate. `SFunc.RunPrefix.keys_of_tree` says that along the spine of any run of a checked
tree, every in-frame `SSTORE` and `TSTORE` pops a key that matches a symbolic word the checker
accepted (`okS`, `okT`). The run may end at a cut, so the statement
covers every attempted store, whether or not it changes the word (J10). Which words
are accepted is the caller's statement: the producer of the annotation is untrusted.

Contract-neutral; written for the Uniswap v4 `swap` slice (goal `blanc-uniswap-line-v1`).
-/

namespace Blanc.Lift.Keys

open Jaune Blanc.Lift Blanc.Lift.WordBits

/-! ### Symbolic words -/

inductive SVal : Type
  | top
  | const (v : U256)
  | base (c : U256)
  | andc (a : SVal) (m : U256)
  | sext (a : SVal) (b : U256)
  | hash (a b : SVal) (d : U256)
  | nein (cs : List U256)
deriving DecidableEq

/-- What a symbolic word says of a concrete word, `B` being the ghost base and `H` the byte
strings hashed so far: a hash names a word of the hash of two words whose 64 bytes are in `H`. -/
def SVal.Matches (B : U256) (H : List Bytes) : SVal → U256 → Prop
  | .top, _ => True
  | .const v, w => w = v
  | .base c, w => w = B + c
  | .andc a m, w => ∃ x, SVal.Matches B H a x ∧ w = x &&& m
  | .sext a b, w => ∃ x, SVal.Matches B H a x ∧ w = U256.signextend b x
  | .hash a b d, w => ∃ x y, SVal.Matches B H a x ∧ SVal.Matches B H b y ∧
      x.toBytes ++ y.toBytes ∈ H ∧ w = keccakTwoWords x y + d
  | .nein cs, w => w ∉ cs

/-- A description stays true when more byte strings count as hashed. -/
theorem SVal.Matches.mono {B : U256} {H H' : List Bytes} (hH : ∀ x ∈ H, x ∈ H') :
    ∀ {a : SVal} {w : U256}, a.Matches B H w → a.Matches B H' w
  | .top, _, _ => trivial
  | .const _, _, h => h
  | .base _, _, h => h
  | .andc _ _, _, ⟨x, hx, he⟩ => ⟨x, SVal.Matches.mono hH hx, he⟩
  | .sext _ _, _, ⟨x, hx, he⟩ => ⟨x, SVal.Matches.mono hH hx, he⟩
  | .hash _ _ _, _, ⟨x, y, hx, hy, hm, he⟩ =>
    ⟨x, y, SVal.Matches.mono hH hx, SVal.Matches.mono hH hy, hH _ hm, he⟩
  | .nein _, _, h => h

/-- `a` says at least what `b` says, below a mask, a `signextend` or a hash of the same constant
(the structural part, for the arguments). -/
def SVal.leS : SVal → SVal → Bool
  | .andc a m, .andc b m' => m == m' && (b == .top || a == b || SVal.leS a b)
  | .sext a c, .sext b c' => c == c' && (b == .top || a == b || SVal.leS a b)
  | .hash a b d, .hash a' b' d' =>
    d == d' && (a' == .top || a == a' || SVal.leS a a') && (b' == .top || b == b' || SVal.leS b b')
  | _, _ => false

/-- `a` says at least what `b` says: `b` is unknown, or the same word, or (structurally) the same
shape with less precise arguments. -/
def SVal.le (a b : SVal) : Bool := b == .top || a == b || SVal.leS a b

theorem SVal.Matches.of_le {B : U256} {H : List Bytes} :
    ∀ {a b : SVal} {w : U256}, a.le b = true → a.Matches B H w → b.Matches B H w
  | a, b, w, h, hm => by
    unfold SVal.le at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | h
    · trivial
    · exact hm
    · cases a <;> cases b <;> simp only [SVal.leS, Bool.false_eq_true, Bool.and_eq_true,
        beq_iff_eq] at h
      case andc.andc a m b m' =>
        obtain ⟨rfl, h⟩ := h
        obtain ⟨x, hx, rfl⟩ := hm
        exact ⟨x, SVal.Matches.of_le (by unfold SVal.le; simpa only [Bool.or_eq_true, beq_iff_eq]
          using h) hx, rfl⟩
      case sext.sext a c b c' =>
        obtain ⟨rfl, h⟩ := h
        obtain ⟨x, hx, rfl⟩ := hm
        exact ⟨x, SVal.Matches.of_le (by unfold SVal.le; simpa only [Bool.or_eq_true, beq_iff_eq]
          using h) hx, rfl⟩
      case hash.hash a b d a' b' d' =>
        obtain ⟨⟨rfl, h1⟩, h2⟩ := h
        obtain ⟨x, y, hx, hy, hmem, rfl⟩ := hm
        exact ⟨x, y,
          SVal.Matches.of_le (by unfold SVal.le; simpa only [Bool.or_eq_true, beq_iff_eq] using h1) hx,
          SVal.Matches.of_le (by unfold SVal.le; simpa only [Bool.or_eq_true, beq_iff_eq] using h2) hy,
          hmem, rfl⟩

/-- What a `JUMPI` condition decides when it is a known constant. -/
def SVal.jumps? : SVal → Option Bool
  | .const w => some (w != 0)
  | _ => none

/-- `ADD` of the top two words, `x` on top. -/
def addV : SVal → SVal → SVal
  | .const x, .const y => .const (x + y)
  | .base c, .const v => .base (c + v)
  | .const v, .base c => .base (c + v)
  | .hash a b d, .const v => .hash a b (d + v)
  | .const v, .hash a b d => .hash a b (d + v)
  | _, _ => .top

theorem addV_sound {B u v : U256} {H : List Bytes} {x y : SVal} (hx : x.Matches B H u)
    (hy : y.Matches B H v) : (addV x y).Matches B H (u + v) := by
  unfold addV
  split <;> simp only [SVal.Matches] at hx hy ⊢
  · rw [hx, hy]
  · rw [hx, hy, U256.add_assoc]
  · rw [hx, hy, U256.add_comm, U256.add_assoc]
  · obtain ⟨x, y, h1, h2, h3, rfl⟩ := hx
    exact ⟨x, y, h1, h2, h3, by rw [hy, U256.add_assoc]⟩
  · obtain ⟨x, y, h1, h2, h3, rfl⟩ := hy
    exact ⟨x, y, h1, h2, h3, by rw [hx, U256.add_comm, U256.add_assoc]⟩

/-- `AND` of the top two words, `x` on top. -/
def andV : SVal → SVal → SVal
  | .const x, .const y => .const (x &&& y)
  | .const m, a => .andc a m
  | a, .const m => .andc a m
  | _, _ => .top

theorem andV_sound {B u v : U256} {H : List Bytes} {x y : SVal} (hx : x.Matches B H u)
    (hy : y.Matches B H v) : (andV x y).Matches B H (U256.and u v) := by
  change (andV x y).Matches B H (u &&& v)
  unfold andV
  split
  · simp only [SVal.Matches] at hx hy ⊢; rw [hx, hy]
  · simp only [SVal.Matches] at hx ⊢; exact ⟨v, hy, by rw [hx, U256.and_comm]⟩
  · simp only [SVal.Matches] at hy ⊢; exact ⟨u, hx, by rw [hy]⟩
  · trivial

/-- `EQ` of the top two words: decided when both are known, or when a constant meets a word known
to differ from it (`nein`). -/
def eqV : SVal → SVal → SVal
  | .const x, .const y => .const (U256.eqCheck x y)
  | .const x, .nein cs => if x ∈ cs then .const 0 else .top
  | .nein cs, .const y => if y ∈ cs then .const 0 else .top
  | _, _ => .top

private theorem eqCheck_of_ne {u v : U256} (h : u ≠ v) : U256.eqCheck u v = 0 := by
  unfold U256.eqCheck; rw [if_neg h]

theorem eqV_sound {B u v : U256} {H : List Bytes} {x y : SVal} (hx : x.Matches B H u)
    (hy : y.Matches B H v) : (eqV x y).Matches B H (U256.eqCheck u v) := by
  unfold eqV
  split
  · simp only [SVal.Matches] at hx hy ⊢; rw [hx, hy]
  · rename_i c cs
    split
    · rename_i hc
      simp only [SVal.Matches] at hx hy ⊢
      subst hx
      exact eqCheck_of_ne fun h : u = v => hy (h ▸ hc)
    · trivial
  · rename_i cs c
    split
    · rename_i hc
      simp only [SVal.Matches] at hx hy ⊢
      subst hy
      exact eqCheck_of_ne fun h : u = v => hx (h ▸ hc)
    · trivial
  · trivial

/-- `SIGNEXTEND` with the byte index `x` on top. -/
def sextV : SVal → SVal → SVal
  | .const b, a => .sext a b
  | _, _ => .top

theorem sextV_sound {B u v : U256} {H : List Bytes} {x y : SVal} (hx : x.Matches B H u)
    (hy : y.Matches B H v) : (sextV x y).Matches B H (U256.signextend u v) := by
  unfold sextV
  split
  · simp only [SVal.Matches] at hx ⊢; exact ⟨v, hy, by rw [hx]⟩
  · trivial

/-- `KECCAK256` of the stack's offset `o` and size `z`, with the scratch words `m0`, `m1`. -/
def keccV (o z m0 m1 : SVal) : SVal :=
  if o = .const 0 ∧ z = .const (Nat.toU256 0x40) then .hash m0 m1 0 else .top

/-- `MSTORE` at offset `o` of value `v` on the scratch words. -/
def mstoreK (o v m0 m1 : SVal) : SVal × SVal :=
  match o with
  | .const i =>
    if i.toNat = 0 then (v, m1) else if i.toNat = 0x20 then (m0, v)
    else if 0x40 ≤ i.toNat then (m0, m1) else (.top, .top)
  | _ => (.top, .top)

/-! ### Abstract states -/

structure KState : Type where
  stk : List SVal
  m0 : SVal
  m1 : SVal
deriving DecidableEq

/-- An abstract state describes the top of the stack and the two scratch words. -/
def KState.Matches (B : U256) (H : List Bytes) (a : KState) (s : Frame.State) : Prop :=
  (∃ S base, s.stack = S ++ base ∧ List.Forall₂ (SVal.Matches B H) a.stk S) ∧
    a.m0.Matches B H (s.memory.wordAt 0) ∧ a.m1.Matches B H (s.memory.wordAt 0x20)

theorem KState.Matches.mono {B : U256} {H H' : List Bytes} {a : KState} {s : Frame.State}
    (hH : ∀ x ∈ H, x ∈ H') (hm : a.Matches B H s) : a.Matches B H' s := by
  obtain ⟨⟨S, base, hs, hf⟩, h0, h1⟩ := hm
  exact ⟨⟨S, base, hs, hf.imp fun _ _ h => h.mono hH⟩, h0.mono hH, h1.mono hH⟩

theorem KState.Matches.app {B : U256} {H : List Bytes} {a : KState} {s : Frame.State}
    (hm : a.Matches B H s) (L : List Bytes) : a.Matches B (H ++ L) s :=
  hm.mono fun _ hx => List.mem_append_left _ hx

/-- The words `t` describes are a prefix of those `a` describes, each no more precise. -/
def stkLe : List SVal → List SVal → Bool
  | _, [] => true
  | x :: a, y :: t => x.le y && stkLe a t
  | [], _ :: _ => false

def KState.le (a t : KState) : Bool := stkLe a.stk t.stk && a.m0.le t.m0 && a.m1.le t.m1

theorem stkLe_sound {B : U256} {H : List Bytes} :
    ∀ {a t : List SVal} {S base : List U256}, stkLe a t = true →
    List.Forall₂ (SVal.Matches B H) a S →
    ∃ S' base', S ++ base = S' ++ base' ∧ List.Forall₂ (SVal.Matches B H) t S'
  | _, [], S, base, _, _ => ⟨[], S ++ base, rfl, .nil⟩
  | x :: a, y :: t, _, base, h, .cons hxw hrest => by
    simp only [stkLe, Bool.and_eq_true] at h
    obtain ⟨S', base', he, hm⟩ := stkLe_sound h.2 hrest
    exact ⟨_ :: S', base', by rw [List.cons_append, he]; rfl, .cons (hxw.of_le h.1) hm⟩
  | [], _ :: _, _, _, h, _ => by simp only [stkLe, Bool.false_eq_true] at h

theorem KState.Matches.of_le {B : U256} {H : List Bytes} {a t : KState} {s : Frame.State}
    (h : a.le t = true) (hm : a.Matches B H s) : t.Matches B H s := by
  simp only [KState.le, Bool.and_eq_true] at h
  obtain ⟨⟨S, base, hs, hf⟩, h0, h1⟩ := hm
  obtain ⟨S', base', he, hf'⟩ := stkLe_sound h.1.1 hf
  exact ⟨⟨S', base', hs.trans he, hf'⟩, h0.of_le h.1.2, h1.of_le h.2⟩

theorem KState.Matches.congr {B : U256} {H : List Bytes} {a : KState} {s s' : Frame.State}
    (hst : s'.stack = s.stack) (hmem : s'.memory.ByteEq s.memory) (hm : a.Matches B H s) :
    a.Matches B H s' := by
  obtain ⟨⟨S, base, hs, hf⟩, h0, h1⟩ := hm
  have hw : ∀ i, s'.memory.wordAt i = s.memory.wordAt i :=
    fun _ => Memory.wordAt_eq_of_agreeOn (fun j _ _ => hmem j)
  exact ⟨⟨S, base, hst.trans hs, hf⟩, by rw [hw]; exact h0, by rw [hw]; exact h1⟩

theorem KState.Matches.of_stk {B : U256} {H : List Bytes} {a : KState} {l : List SVal}
    {s : Frame.State} (hm : a.Matches B H s) (heq : a.stk = l) :
    KState.Matches B H ⟨l, a.m0, a.m1⟩ s := by
  obtain ⟨⟨S, base, hs, hf⟩, h0, h1⟩ := hm
  exact ⟨⟨S, base, hs, heq ▸ hf⟩, h0, h1⟩

/-- Dropping `n` described words keeps the description of what is left. -/
theorem forall₂_drop_append {B : U256} {H : List Bytes} (n : Nat) :
    ∀ {a : List SVal} {S base : List U256}, List.Forall₂ (SVal.Matches B H) a S →
    ∃ S' base', (S ++ base).drop n = S' ++ base' ∧ List.Forall₂ (SVal.Matches B H) (a.drop n) S'
  | [], [], base, .nil => ⟨[], base.drop n, by simp only [List.nil_append], by
      simp only [List.drop_nil]; exact .nil⟩
  | x :: a, w :: S, base, .cons hxw hrest => by
    cases n with
    | zero => exact ⟨w :: S, base, rfl, .cons hxw hrest⟩
    | succ n =>
      obtain ⟨S', base', he, hm⟩ := forall₂_drop_append n hrest (base := base)
      exact ⟨S', base', by rw [List.cons_append, List.drop_succ_cons, he], by
        rw [List.drop_succ_cons]; exact hm⟩

/-! ### The abstract step -/

/-- The abstract effect of a stack shape: popped words go, a pushed word is unknown. -/
def kShape : Shape → List SVal → Option (List SVal)
  | .pops n push, a =>
    if n ≤ a.length then some ((if push then [.top] else []) ++ a.drop n) else none
  | .shuffle (.dup i), a => a[i]?.map (· :: a)
  | .shuffle (.swap i), a => Jaune.List.swap a i
  | .shuffle (.exchange _ _), _ => none

theorem forall₂_set' {B : U256} {H : List Bytes} {x : SVal} {w : U256} (hxw : x.Matches B H w) :
    ∀ (i : Nat) {a : List SVal} {S : List U256}, List.Forall₂ (SVal.Matches B H) a S →
      List.Forall₂ (SVal.Matches B H) (a.set i x) (S.set i w)
  | _, [], [], .nil => .nil
  | 0, _ :: _, _ :: _, .cons _ rest => .cons hxw rest
  | i + 1, _ :: _, _ :: _, .cons h rest => .cons h (forall₂_set' hxw i rest)

theorem kShape_sound {B : U256} {H : List Bytes} {sh : Shape} {a a' : List SVal}
    {S base after : List U256} (hk : kShape sh a = some a') (hm : List.Forall₂ (SVal.Matches B H) a S)
    (hold : sh.Holds (S ++ base) after) :
    ∃ S', after = S' ++ base ∧ List.Forall₂ (SVal.Matches B H) a' S' := by
  have hlen := hm.length_eq
  match sh, hk, hold with
  | .pops n push, hk, hold =>
    simp only [kShape] at hk
    by_cases hn : n ≤ a.length
    · rw [if_pos hn, Option.some.injEq] at hk
      subst hk
      obtain ⟨args, rest, hb, hl, ha⟩ := hold
      have hrest : rest = S.drop n ++ base := by
        have h2 := congrArg (List.drop n) hb
        rw [List.drop_append_of_le_length (by omega), ← hl, List.drop_left, hl] at h2
        exact h2.symm
      have hd : List.Forall₂ (SVal.Matches B H) (a.drop n) (S.drop n) := List.forall₂_drop n hm
      cases push with
      | false =>
        rw [if_neg (by simp only [Bool.false_eq_true, not_false_eq_true])] at ha
        exact ⟨S.drop n, by rw [ha, hrest], hd⟩
      | true =>
        rw [if_pos rfl] at ha
        obtain ⟨w, hw⟩ := ha
        exact ⟨w :: S.drop n, by rw [hw, hrest]; rfl, .cons trivial hd⟩
    · rw [if_neg hn] at hk; cases hk
  | .shuffle (.dup i), hk, hold =>
    simp only [kShape, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, rfl⟩ := hk
    obtain ⟨w, hw, hvw⟩ := forall₂_getElem? hm hv
    have hi : i < S.length := (List.getElem?_eq_some_iff.mp hw).1
    simp only [Shape.Holds, Shuffle.apply] at hold
    rw [List.getElem?_append_left hi, hw, Option.map_some, Option.some.injEq] at hold
    exact ⟨w :: S, by rw [← hold]; rfl, .cons hvw hm⟩
  | .shuffle (.swap i), hk, hold =>
    simp only [kShape] at hk
    simp only [Shape.Holds, Shuffle.apply] at hold
    cases hm with
    | nil => simp only [Jaune.List.swap, reduceCtorEq] at hk
    | @cons x w xs ws hxw rest =>
      simp only [Jaune.List.swap, Option.bind_eq_bind] at hk hold
      cases hy : xs[i]? with
      | none => rw [hy] at hk; simp only [Option.bind_none, reduceCtorEq] at hk
      | some y =>
        rw [hy] at hk
        simp only [Option.bind_some, Option.some.injEq] at hk
        subst hk
        obtain ⟨z, hz, hyz⟩ := forall₂_getElem? rest hy
        have hi : i < ws.length := (List.getElem?_eq_some_iff.mp hz).1
        rw [List.cons_append] at hold
        dsimp only at hold
        rw [List.getElem?_append_left hi, hz] at hold
        simp only [Option.bind_some, Option.some.injEq] at hold
        exact ⟨z :: ws.set i w, by rw [← hold, List.set_append_left _ _ hi]; rfl,
          .cons hyz (forall₂_set' hxw i rest)⟩
  | .shuffle (.exchange _ _), hk, _ =>
    simp only [kShape, reduceCtorEq] at hk

/-- The abstract effect of one non-jump instruction. -/
def kNext : NextOp → KState → Option KState
  | .push bs _, a => some ⟨.const bs.toU256 :: a.stk, a.m0, a.m1⟩
  | .plain .add, ⟨x :: y :: r, m0, m1⟩ => some ⟨addV x y :: r, m0, m1⟩
  | .plain .and, ⟨x :: y :: r, m0, m1⟩ => some ⟨andV x y :: r, m0, m1⟩
  | .plain .signextend, ⟨x :: y :: r, m0, m1⟩ => some ⟨sextV x y :: r, m0, m1⟩
  | .plain .eq, ⟨x :: y :: r, m0, m1⟩ => some ⟨eqV x y :: r, m0, m1⟩
  | .plain .keccak256, ⟨o :: z :: r, m0, m1⟩ => some ⟨keccV o z m0 m1 :: r, m0, m1⟩
  | .plain .mstore, ⟨o :: v :: r, m0, m1⟩ => some ⟨r, (mstoreK o v m0 m1).1, (mstoreK o v m0 m1).2⟩
  | n, a => (nextShape n).bind fun sh => (kShape sh a.stk).map fun stk' =>
      if nextOpPreservesMem n then ⟨stk', a.m0, a.m1⟩ else ⟨stk', .top, .top⟩

private theorem matches_two {B : U256} {H : List Bytes} {x y : SVal} {r : List SVal}
    {s : Frame.State}
    (hm : ∃ S base, s.stack = S ++ base ∧ List.Forall₂ (SVal.Matches B H) (x :: y :: r) S) :
    ∃ u v R base, s.stack = u :: v :: (R ++ base) ∧ x.Matches B H u ∧ y.Matches B H v ∧
      List.Forall₂ (SVal.Matches B H) r R := by
  obtain ⟨S, base, hs, hf⟩ := hm
  cases hf with
  | cons hx hf =>
    cases hf with
    | cons hy hr => exact ⟨_, _, _, base, by rw [hs]; rfl, hx, hy, hr⟩

/-- **The hashed value is described**, under `H` and the byte string the step hashes. -/
theorem keccV_sound {B : U256} {H : List Bytes} {o z m0 m1 : SVal} {i sz : U256} {mem : Memory}
    (ho : o.Matches B H i) (hz : z.Matches B H sz) (h0 : m0.Matches B H (mem.wordAt 0))
    (h1 : m1.Matches B H (mem.wordAt 0x20)) :
    (keccV o z m0 m1).Matches B (H ++ [(mem.read i.toNat sz.toNat).1])
      (mem.read i.toNat sz.toNat).1.keccak := by
  unfold keccV
  split
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := hc
    simp only [SVal.Matches] at ho hz ⊢
    subst ho hz
    have h64 : (Nat.toU256 0x40).toNat = 32 + 32 := by decide
    have hr : (mem.read (0 : U256).toNat (Nat.toU256 0x40).toNat).1 =
        (mem.wordAt 0).toBytes ++ (mem.wordAt 0x20).toBytes := by
      rw [show (0 : U256).toNat = 0 from rfl, h64, Memory.read_append, Memory.read_wordAt_bytes,
        Memory.read_wordAt_bytes]
    have hsub : ∀ x ∈ H, x ∈ H ++ [(mem.read (0 : U256).toNat (Nat.toU256 0x40).toNat).1] :=
      fun _ hx => List.mem_append_left _ hx
    refine ⟨_, _, h0.mono hsub, h1.mono hsub, ?_, ?_⟩
    · rw [hr]; exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [U256.add_zero, keccakTwoWords, keccakBytes, hr]
  · trivial

theorem mstoreK_sound {B : U256} {H : List Bytes} {o v m0 m1 : SVal} {i x : U256} {mem : Memory}
    (ho : o.Matches B H i) (hv : v.Matches B H x) (h0 : m0.Matches B H (mem.wordAt 0))
    (h1 : m1.Matches B H (mem.wordAt 0x20)) :
    (mstoreK o v m0 m1).1.Matches B H ((mem.write i.toNat x.toBytes).wordAt 0) ∧
      (mstoreK o v m0 m1).2.Matches B H ((mem.write i.toNat x.toBytes).wordAt 0x20) := by
  have hlen : x.toBytes.length = 32 := rfl
  unfold mstoreK
  split
  · rename_i c
    simp only [SVal.Matches] at ho
    subst ho
    by_cases hz : i.toNat = 0
    · rw [if_pos hz, hz, Memory.wordAt_write_self,
        Memory.wordAt_write_disjoint _ _ _ _ (by rw [hlen]; omega)]
      exact ⟨hv, h1⟩
    · rw [if_neg hz]
      by_cases h20 : i.toNat = 0x20
      · rw [if_pos h20, h20, Memory.wordAt_write_self,
          Memory.wordAt_write_disjoint _ _ _ _ (by omega)]
        exact ⟨h0, hv⟩
      · rw [if_neg h20]
        by_cases h40 : 0x40 ≤ i.toNat
        · rw [if_pos h40, Memory.wordAt_write_disjoint _ _ _ _ (by omega),
            Memory.wordAt_write_disjoint _ _ _ _ (by omega)]
          exact ⟨h0, h1⟩
        · rw [if_neg h40]; exact ⟨trivial, trivial⟩
  · exact ⟨trivial, trivial⟩

/-- The byte string an instruction `op` hashes from the state `s`: the memory a `KECCAK256`
reads at its offset and size (`Blanc.Chain.hashedAt?`'s notion), nothing for any other. -/
def opPre (op : Option Op) (s : Frame.State) : List Bytes :=
  match op, s.stack with
  | some (.next (.plain .keccak256)), off :: size :: _ => [(s.memory.read off.toNat size.toNat).1]
  | _, _ => []

/-- The byte string a node's step hashes, if it is a `KECCAK256`. -/
def nodePre (nd : Frame.Run.Node) : List Bytes :=
  opPre (nd.start.context.code.getOp nd.start.pc) nd.start.state

theorem nodePre_of_getOp {nd : Frame.Run.Node} {op : Op}
    (h : nd.start.context.code.getOp nd.start.pc = some op) :
    nodePre nd = opPre (some op) nd.start.state := by
  unfold nodePre; rw [h]

/-- **One abstract step is sound**: every successful instruction keeps the description, under
the byte strings hashed so far and the one this step hashes. -/
theorem kNext_sound {B : U256} {H : List Bytes} {ctx : CallContext} {s s' : Frame.State}
    {n : NextOp} {a a' : KState} (hk : kNext n a = some a') (hm : a.Matches B H s)
    (run : NextOp.Run ctx s n s') : a'.Matches B (H ++ opPre (some (.next n)) s) s' := by
  obtain ⟨hstk, h0, h1⟩ := hm
  unfold kNext at hk
  split at hk
  · -- push
    rename_i bs hb
    cases hk
    refine KState.Matches.app ?_ _
    obtain ⟨S, base, hs, hf⟩ := hstk
    have hm' := NextOp.Run.byteEq_of_preservesMem (n := .push bs hb) rfl run
    have hw : ∀ i, s'.memory.wordAt i = s.memory.wordAt i :=
      fun _ => Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)
    refine ⟨⟨_ :: S, base, by rw [nodeRun_push (NodeRun.of_nextOpRun run), hs]; rfl,
      .cons rfl hf⟩, by rw [hw]; exact h0, by rw [hw]; exact h1⟩
  · -- add
    cases hk
    refine KState.Matches.app ?_ _
    obtain ⟨u, v, R, base, hs, hx, hy, hr⟩ := matches_two hstk
    have hst := nodeRun_binary (f := (· + ·)) rfl hs (NodeRun.of_nextOpRun run)
    have hm' := NextOp.Run.byteEq_of_preservesMem (n := .plain .add) rfl run
    refine ⟨⟨_ :: R, base, hst, .cons (addV_sound hx hy) hr⟩, ?_, ?_⟩
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h0
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h1
  · -- and
    cases hk
    refine KState.Matches.app ?_ _
    obtain ⟨u, v, R, base, hs, hx, hy, hr⟩ := matches_two hstk
    have hst := nodeRun_binary (f := U256.and) rfl hs (NodeRun.of_nextOpRun run)
    have hm' := NextOp.Run.byteEq_of_preservesMem (n := .plain .and) rfl run
    refine ⟨⟨_ :: R, base, hst, .cons (andV_sound hx hy) hr⟩, ?_, ?_⟩
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h0
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h1
  · -- signextend
    cases hk
    refine KState.Matches.app ?_ _
    obtain ⟨u, v, R, base, hs, hx, hy, hr⟩ := matches_two hstk
    have hst := nodeRun_binary (f := U256.signextend) rfl hs (NodeRun.of_nextOpRun run)
    have hm' := NextOp.Run.byteEq_of_preservesMem (n := .plain .signextend) rfl run
    refine ⟨⟨_ :: R, base, hst, .cons (sextV_sound hx hy) hr⟩, ?_, ?_⟩
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h0
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h1
  · -- eq
    cases hk
    refine KState.Matches.app ?_ _
    obtain ⟨u, v, R, base, hs, hx, hy, hr⟩ := matches_two hstk
    have hst := nodeRun_binary (f := U256.eqCheck) rfl hs (NodeRun.of_nextOpRun run)
    have hm' := NextOp.Run.byteEq_of_preservesMem (n := .plain .eq) rfl run
    refine ⟨⟨_ :: R, base, hst, .cons (eqV_sound hx hy) hr⟩, ?_, ?_⟩
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h0
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h1
  · -- keccak256
    cases hk
    obtain ⟨u, v, R, base, hs, hx, hy, hr⟩ := matches_two hstk
    obtain ⟨hst, hm', -⟩ := step_keccak256 hs run
    have hp : opPre (some (.next (.plain .keccak256))) s = [(s.memory.read u.toNat v.toNat).1] := by
      unfold opPre; rw [hs]
    rw [hp]
    have hsub : ∀ x ∈ H, x ∈ H ++ [(s.memory.read u.toNat v.toNat).1] :=
      fun _ hx => List.mem_append_left _ hx
    refine ⟨⟨_ :: R, base, hst, .cons (keccV_sound hx hy h0 h1) (hr.imp fun _ _ h => h.mono hsub)⟩,
      ?_, ?_⟩
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h0.mono hsub
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h1.mono hsub
  · -- mstore
    cases hk
    refine KState.Matches.app ?_ _
    obtain ⟨u, v, R, base, hs, hx, hy, hr⟩ := matches_two hstk
    obtain ⟨hst, hmem, -⟩ := step_mstore hs run
    obtain ⟨h0', h1'⟩ := mstoreK_sound hx hy h0 h1
    exact ⟨⟨R, base, hst, hr⟩, by rw [hmem]; exact h0', by rw [hmem]; exact h1'⟩
  · -- every other instruction, by its shape
    refine KState.Matches.app ?_ _
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hk
    obtain ⟨sh, hsh, stk', hks, rfl⟩ := hk
    obtain ⟨S, base, hs, hf⟩ := hstk
    have hold : sh.Holds s.stack s'.stack := by
      by_cases hmsg : ∃ x, n = .message x
      · obtain ⟨x, rfl⟩ := hmsg
        simp only [nextShape, Option.some.injEq] at hsh
        subst hsh
        have hle : MessageOp.arity x ≤ s.stack.length := by
          simp only [kShape] at hks
          by_cases hn : MessageOp.arity x ≤ a.stk.length
          · rw [hs, List.length_append, ← hf.length_eq]; omega
          · rw [if_neg hn] at hks; cases hks
        exact messageRun_shape (messageStackLaw_all _ x) hle (NodeRun.of_nextOpRun run)
      · exact nodeRun_shape hsh (fun x h => hmsg ⟨x, h⟩) (NodeRun.of_nextOpRun run)
    rw [hs] at hold
    obtain ⟨S', hS', hf'⟩ := kShape_sound hks hf hold
    by_cases hpm : nextOpPreservesMem n = true
    · rw [if_pos hpm]
      have hm' := NextOp.Run.byteEq_of_preservesMem hpm run
      refine ⟨⟨S', base, hS', hf'⟩, ?_, ?_⟩
      · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h0
      · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h1
    · rw [if_neg hpm]
      exact ⟨⟨S', base, hS', hf'⟩, trivial, trivial⟩

/-! ### The tree checker -/

/-- A store's key is accepted: `okS` for `SSTORE`, `okT` for `TSTORE`. -/
def storeOk (okS okT : SVal → Bool) : NextOp → List SVal → Bool
  | .plain .sstore, v :: _ => okS v
  | .plain .sstore, [] => false
  | .plain .tstore, v :: _ => okT v
  | .plain .tstore, [] => false
  | _, _ => true

/-- A jump or call target is annotated and its annotation admits the state. -/
def targetOk (ann : List (Option KState)) (k : Nat) (a : KState) : Bool :=
  match ann[k]? with
  | some (some t) => a.le t
  | _ => false

/-- A symbolic instruction transfer. Its soundness is required in the context
of the analyzed frame, which stays fixed through internal function calls. -/
abbrev KeyStep := NextOp → KState → Option KState

def StepSound (transfer : KeyStep) (B : U256) (ctx : CallContext) : Prop :=
  ∀ {H : List Bytes} {s s' : Frame.State} {n : NextOp} {a a' : KState},
    transfer n a = some a' → a.Matches B H s → NextOp.Run ctx s n s' →
      a'.Matches B (H ++ opPre (some (.next n)) s) s'

private theorem StepSound.next {transfer : KeyStep} {B : U256} {nd nx : Frame.Run.Node}
    (valid : StepSound transfer B nd.start.context) (h : nd.parentNext = some nx) :
    StepSound transfer B nx.start.context := by
  rw [(parentNext_context h).1]
  exact valid

def checkKWith (transfer : KeyStep) (es : List Entry) (ann : List (Option KState)) (okS okT : SVal → Bool) :
    KState → SFunc → Bool
  | a, .next n f =>
    storeOk okS okT n a.stk &&
      match transfer n a with
      | some a' => checkKWith transfer es ann okS okT a' f
      | none => false
  | a, .dest f => checkKWith transfer es ann okS okT a f
  | a, .pcAt _ f => checkKWith transfer es ann okS okT ⟨.top :: a.stk, a.m0, a.m1⟩ f
  | a, .branch f g =>
    match a.stk with
    | _ :: c :: r =>
      (c.jumps? == some true || checkKWith transfer es ann okS okT ⟨r, a.m0, a.m1⟩ f) &&
        (c.jumps? == some false || checkKWith transfer es ann okS okT ⟨r, a.m0, a.m1⟩ g)
    | _ => false
  | a, .branchTo f k =>
    match a.stk with
    | _ :: c :: r =>
      (c.jumps? == some false || targetOk ann k ⟨r, a.m0, a.m1⟩) &&
        (c.jumps? == some true || checkKWith transfer es ann okS okT ⟨r, a.m0, a.m1⟩ f)
    | _ => false
  | a, .jump k =>
    match a.stk with
    | _ :: r => targetOk ann k ⟨r, a.m0, a.m1⟩
    | [] => false
  | a, .callNext k f =>
    match a.stk, es[k]? with
    | _ :: r, some e =>
      targetOk ann k ⟨r, a.m0, a.m1⟩ &&
        checkKWith transfer es ann okS okT ⟨List.replicate e.rets .top ++ r.drop e.frame.length, .top, .top⟩ f
    | _, _ => false
  | _, .last _ => true
  | _, .ret => true
  | _, .undefined => true

/-- Every annotated entry's tree checks from its annotation. -/
def entriesKWith (transfer : KeyStep) (fs : List SFunc) (es : List Entry) (ann : List (Option KState))
    (okS okT : SVal → Bool) : Bool :=
  (List.range ann.length).all fun k =>
    match ann[k]? with
    | some (some a) =>
      match fs[k]? with
      | some g => checkKWith transfer es ann okS okT a g
      | none => false
    | _ => true

theorem entriesKWith_entry {transfer : KeyStep} {fs : List SFunc} {es : List Entry} {ann : List (Option KState)}
    {okS okT : SVal → Bool} {k : Nat} {a : KState} {g : SFunc}
    (h : entriesKWith transfer fs es ann okS okT = true) (ha : targetOk ann k a = true)
    (hg : fs[k]? = some g) :
    ∃ t, ann[k]? = some (some t) ∧ a.le t = true ∧ checkKWith transfer es ann okS okT t g = true := by
  unfold targetOk at ha
  split at ha
  · rename_i t ht
    refine ⟨t, ht, ha, ?_⟩
    have hk : k < ann.length := (List.getElem?_eq_some_iff.mp ht).1
    have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
    simp only [ht, hg] at this
    exact this
  · cases ha

/-- Default analysis with a caller-independent transfer. -/
abbrev checkK := checkKWith kNext
abbrev entriesK := entriesKWith kNext

theorem entriesK_entry {fs : List SFunc} {es : List Entry} {ann : List (Option KState)}
    {okS okT : SVal → Bool} {k : Nat} {a : KState} {g : SFunc}
    (h : entriesK fs es ann okS okT = true) (ha : targetOk ann k a = true)
    (hg : fs[k]? = some g) :
    ∃ t, ann[k]? = some (some t) ∧ a.le t = true ∧ checkK es ann okS okT t g = true := by
  exact entriesKWith_entry h ha hg

/-! ### Soundness -/

/-- A node's store, if it is one, pops an accepted key that its description matches under `H`:
`okS` for `SSTORE`, `okT` for `TSTORE`. -/
def KeyOk (B : U256) (H : List Bytes) (okS okT : SVal → Bool) (w : Frame.Run.Node) : Prop :=
  (w.start.context.code.getOp w.start.pc = some (.next (.plain .sstore)) →
      ∃ v, okS v = true ∧ v.Matches B H (w.start.state.stack.headD 0)) ∧
    (w.start.context.code.getOp w.start.pc = some (.next (.plain .tstore)) →
      ∃ v, okT v = true ∧ v.Matches B H (w.start.state.stack.headD 0))

/-- **Every in-frame `SSTORE` and `TSTORE` along `nd`'s spine pops an accepted key**, matched
under `H` and the byte strings the spine's `KECCAK256` steps before it hashed (`P.flatMap
nodePre` for the spine's nodes `P` before it). -/
def StoreKeysOk (B : U256) (H : List Bytes) (okS okT : SVal → Bool) (nd : Frame.Run.Node) : Prop :=
  ∀ P w L, Frame.Run.spine nd.run = P ++ w :: L → KeyOk B (H ++ P.flatMap nodePre) okS okT w

theorem KeyOk.mono {B : U256} {H H' : List Bytes} {okS okT : SVal → Bool} {w : Frame.Run.Node}
    (hH : ∀ x ∈ H, x ∈ H') (h : KeyOk B H okS okT w) : KeyOk B H' okS okT w :=
  ⟨fun hs => (h.1 hs).imp fun _ hv => ⟨hv.1, hv.2.mono hH⟩,
    fun ht => (h.2 ht).imp fun _ hv => ⟨hv.1, hv.2.mono hH⟩⟩

theorem keyOk_of_getOp {B : U256} {H : List Bytes} {okS okT : SVal → Bool} {w : Frame.Run.Node}
    {op : Op} (hop : w.start.context.code.getOp w.start.pc = some op)
    (hs : op ≠ .next (.plain .sstore)) (ht : op ≠ .next (.plain .tstore)) : KeyOk B H okS okT w := by
  rw [KeyOk, hop]
  exact ⟨fun h => absurd (Option.some.inj h) hs, fun h => absurd (Option.some.inj h) ht⟩

theorem StoreKeysOk.cons {B : U256} {H : List Bytes} {okS okT : SVal → Bool}
    {nd nx : Frame.Run.Node} (hpn : nd.parentNext = some nx) (hhere : KeyOk B H okS okT nd)
    (hnx : StoreKeysOk B (H ++ nodePre nd) okS okT nx) : StoreKeysOk B H okS okT nd := by
  intro P w L hsp
  rw [spine_of_parentNext_some hpn] at hsp
  cases P with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hsp
    obtain ⟨rfl, -⟩ := hsp
    simpa only [List.flatMap_nil, List.append_nil] using hhere
  | cons p P =>
    simp only [List.cons_append, List.cons.injEq] at hsp
    obtain ⟨rfl, hsp⟩ := hsp
    simpa only [List.flatMap_cons, List.append_assoc] using hnx P w L hsp

theorem storeKeysOk_cons {B : U256} {H : List Bytes} {okS okT : SVal → Bool}
    {nd nx : Frame.Run.Node} {op : Op} (hop : nd.start.context.code.getOp nd.start.pc = some op)
    (hs : op ≠ .next (.plain .sstore)) (ht : op ≠ .next (.plain .tstore))
    (hpn : nd.parentNext = some nx) (hnx : StoreKeysOk B (H ++ nodePre nd) okS okT nx) :
    StoreKeysOk B H okS okT nd :=
  StoreKeysOk.cons hpn (keyOk_of_getOp hop hs ht) hnx

/-- A spine node's own spine is a suffix of the spine. -/
theorem spine_split_of_mem {nd w : Frame.Run.Node} (hw : w ∈ Frame.Run.spine nd.run) :
    ∃ P, Frame.Run.spine nd.run = P ++ Frame.Run.spine w.run := by
  suffices h : ∀ k (nd : Frame.Run.Node), (Frame.Run.spine nd.run).length ≤ k →
      w ∈ Frame.Run.spine nd.run → ∃ P, Frame.Run.spine nd.run = P ++ Frame.Run.spine w.run from
    h _ nd (Nat.le_refl _) hw
  intro k
  induction k with
  | zero =>
    intro nd hl hw
    rw [Nat.le_zero, List.length_eq_zero_iff] at hl
    rw [hl] at hw; cases hw
  | succ k ih =>
    intro nd hl hw
    cases hpn : nd.parentNext with
    | none =>
      rw [spine_of_parentNext_none hpn, List.mem_singleton] at hw
      subst hw
      exact ⟨[], rfl⟩
    | some nx =>
      rw [spine_of_parentNext_some hpn] at hl hw ⊢
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨[], by rw [List.nil_append, spine_of_parentNext_some hpn]⟩
      · obtain ⟨P, hP⟩ := ih nx (by rw [List.length_cons] at hl; omega) hw
        exact ⟨nd :: P, by rw [hP]; rfl⟩

/-- A store anywhere on the spine pops an accepted key matched under the byte strings hashed
before it (`P`). -/
theorem StoreKeysOk.keyOk_of_mem {B : U256} {H : List Bytes} {okS okT : SVal → Bool}
    {nd w : Frame.Run.Node} (h : StoreKeysOk B H okS okT nd) (hw : w ∈ Frame.Run.spine nd.run) :
    ∃ P L, Frame.Run.spine nd.run = P ++ w :: L ∧ KeyOk B (H ++ P.flatMap nodePre) okS okT w := by
  obtain ⟨P, L, hsp⟩ := List.append_of_mem hw
  exact ⟨P, L, hsp, h P w L hsp⟩

/-- The continuation hypothesis of `keys_of_tree`, one node on. -/
private theorem endOk_shift {B : U256} {H : List Bytes} {okS okT : SVal → Bool}
    {nd nx : Frame.Run.Node} {endN : Option Frame.Run.Node} (hpn : nd.parentNext = some nx)
    (hend : ∀ mid, endN = some mid → ∀ P, Frame.Run.spine nd.run = P ++ Frame.Run.spine mid.run →
      StoreKeysOk B (H ++ P.flatMap nodePre) okS okT mid) :
    ∀ mid, endN = some mid → ∀ P, Frame.Run.spine nx.run = P ++ Frame.Run.spine mid.run →
      StoreKeysOk B ((H ++ nodePre nd) ++ P.flatMap nodePre) okS okT mid := by
  intro mid hm P hP
  have h := hend mid hm (nd :: P) (by rw [spine_of_parentNext_some hpn, hP]; rfl)
  simpa only [List.flatMap_cons, List.append_assoc] using h

private theorem stack_of_popBurn {xs : List U256} {s s' : Frame.State} (h : PopBurn xs s s') :
    s.stack = xs ++ s'.stack := h.stack_eq

private theorem matches_popBurn {B : U256} {H : List Bytes} {x c : SVal} {r : List SVal}
    {m0 m1 : SVal} {d w : U256} {s s' : Frame.State} (hm : KState.Matches B H ⟨x :: c :: r, m0, m1⟩ s)
    (pb : PopBurn [d, w] s s') : KState.Matches B H ⟨r, m0, m1⟩ s' ∧ c.Matches B H w := by
  obtain ⟨⟨S, base, hs, hf⟩, h0, h1⟩ := hm
  have hstk := stack_of_popBurn pb
  have hmem := pb.memory_eq
  cases hf with
  | cons _ hf =>
    cases hf with
    | cons hc hr =>
      rw [hs] at hstk
      simp only [List.cons_append, List.cons.injEq] at hstk
      obtain ⟨-, rfl, hrest⟩ := hstk
      exact ⟨⟨⟨_, base, hrest.symm, hr⟩, by rw [hmem]; exact h0, by rw [hmem]; exact h1⟩, hc⟩

private theorem matches_popBurn1 {B : U256} {H : List Bytes} {x : SVal} {r : List SVal}
    {m0 m1 : SVal} {d : U256} {s s' : Frame.State} (hm : KState.Matches B H ⟨x :: r, m0, m1⟩ s)
    (pb : PopBurn [d] s s') : KState.Matches B H ⟨r, m0, m1⟩ s' := by
  obtain ⟨⟨S, base, hs, hf⟩, h0, h1⟩ := hm
  have hstk := stack_of_popBurn pb
  have hmem := pb.memory_eq
  cases hf with
  | cons _ hr =>
    rw [hs] at hstk
    simp only [List.cons_append, List.singleton_append, List.cons.injEq] at hstk
    exact ⟨⟨_, base, hstk.2.symm, hr⟩, by rw [hmem]; exact h0, by rw [hmem]; exact h1⟩

private theorem jumps_zero {B : U256} {H : List Bytes} {c : SVal} (hc : c.Matches B H 0) :
    (c.jumps? == some true) = false := by
  cases c with
  | const v =>
    simp only [SVal.Matches] at hc
    subst hc
    decide
  | _ => rfl

private theorem jumps_succ {B w : U256} {H : List Bytes} {c : SVal} (hw : w ≠ 0)
    (hc : c.Matches B H w) : (c.jumps? == some false) = false := by
  cases c with
  | const v =>
    simp only [SVal.Matches] at hc
    subst hc
    simp only [SVal.jumps?]
    cases h : (w != 0) with
    | false => exact absurd (by simp only [bne_eq_false_iff_eq] at h; exact h) hw
    | true => rfl
  | _ => rfl

private theorem keyOk_next {B : U256} {H : List Bytes} {okS okT : SVal → Bool}
    {nd : Frame.Run.Node} {n : NextOp} {a : KState}
    (hAt' : nd.start.context.code.getOp nd.start.pc = some (.next n))
    (hok : storeOk okS okT n a.stk = true) (hm : a.Matches B H nd.start.state) :
    KeyOk B H okS okT nd := by
  obtain ⟨⟨S, base, hs, hfa⟩, -, -⟩ := hm
  rw [KeyOk, hAt']
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain rfl := Op.next.inj (Option.some.inj h)
    cases hstk : a.stk with
    | nil => simp only [hstk, storeOk, Bool.false_eq_true] at hok
    | cons v r =>
      rw [hstk] at hfa hok
      cases hfa with
      | cons hv _ =>
        simp only [storeOk] at hok
        exact ⟨_, hok, by rw [hs]; exact hv⟩
  · obtain rfl := Op.next.inj (Option.some.inj h)
    cases hstk : a.stk with
    | nil => simp only [hstk, storeOk, Bool.false_eq_true] at hok
    | cons v r =>
      rw [hstk] at hfa hok
      cases hfa with
      | cons hv _ =>
        simp only [storeOk] at hok
        exact ⟨_, hok, by rw [hs]; exact hv⟩

private theorem storeKeysOk_last {B : U256} {H : List Bytes} {okS okT : SVal → Bool}
    {nd : Frame.Run.Node} (hpn : nd.parentNext = none) (here : KeyOk B H okS okT nd) :
    StoreKeysOk B H okS okT nd := by
  intro P w L hsp
  rw [spine_of_parentNext_none hpn] at hsp
  cases P with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hsp
    obtain ⟨rfl, -⟩ := hsp
    simpa only [List.flatMap_nil, List.append_nil] using here
  | cons _ P =>
    simp only [List.cons_append, List.cons.injEq] at hsp
    cases P <;> simp only [List.nil_append, List.cons_append, reduceCtorEq, and_false] at hsp

private theorem keyOk_cut {transfer : KeyStep} {B : U256} {H : List Bytes} {okS okT : SVal → Bool}
    {nd : Frame.Run.Node} {f : SFunc} {a : KState} {es : List Entry} {ann : List (Option KState)}
    (hop : nd.start.context.code.getOp nd.start.pc = f.headOp)
    (hf : checkKWith transfer es ann okS okT a f = true) (hm : a.Matches B H nd.start.state) :
    KeyOk B H okS okT nd := by
  cases f with
  | next n f =>
    simp only [checkKWith, Bool.and_eq_true] at hf
    exact keyOk_next hop hf.1 hm
  | _ => rw [KeyOk, hop]; constructor <;> intro h <;> cases h

/-- **Soundness of the store-key checker.** Along the spine of any run of a checked tree, from a
state its abstract state describes under the byte strings `H` hashed so far, every `SSTORE` and
`TSTORE` pops an accepted key, matched under `H` and what the spine hashed before it; the spine
after the tree returns is the caller's (`hend`), under `H` and what the spine hashed up to it. -/
theorem SFunc.RunPrefix.keys_of_treeWith {transfer : KeyStep} {c : Cert} {ann : List (Option KState)}
    {okS okT : SVal → Bool} {B : U256}
    (hent : entriesKWith transfer c.prog c.entries ann okS okT = true) :
    ∀ {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node} {a : KState}
      {H : List Bytes},
    SFunc.RunPrefix c nd f endN → StepSound transfer B nd.start.context →
    checkKWith transfer c.entries ann okS okT a f = true →
    a.Matches B H nd.start.state →
    (∀ mid, endN = some mid → ∀ P, Frame.Run.spine nd.run = P ++ Frame.Run.spine mid.run →
      StoreKeysOk B (H ++ P.flatMap nodePre) okS okT mid) →
    StoreKeysOk B H okS okT nd := by
  intro nd f endN a H hs
  induction hs generalizing a H with
  | zero d hop hpn pb _ ih =>
    intro sound hf hm hend
    simp only [checkKWith] at hf
    split at hf
    · rename_i x c' r heq
      have hm' := hm.of_stk heq
      obtain ⟨hmr, hc⟩ := matches_popBurn hm' pb
      simp only [Bool.and_eq_true, jumps_zero hc, Bool.false_or] at hf
      exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
        (ih (sound.next hpn) hf.1 (hmr.app _) (endOk_shift hpn hend))
    · cases hf
  | succ d w hw hop hpn pb _ ih =>
    intro sound hf hm hend
    simp only [checkKWith] at hf
    split at hf
    · rename_i x c' r heq
      have hm' := hm.of_stk heq
      obtain ⟨hmr, hc⟩ := matches_popBurn hm' pb
      simp only [Bool.and_eq_true, jumps_succ hw hc, Bool.false_or] at hf
      exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
        (ih (sound.next hpn) hf.2 (hmr.app _) (endOk_shift hpn hend))
    · cases hf
  | toZero d hop hpn pb _ ih =>
    intro sound hf hm hend
    simp only [checkKWith] at hf
    split at hf
    · rename_i x c' r heq
      have hm' := hm.of_stk heq
      obtain ⟨hmr, hc⟩ := matches_popBurn hm' pb
      simp only [Bool.and_eq_true, jumps_zero hc, Bool.false_or] at hf
      exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
        (ih (sound.next hpn) hf.2 (hmr.app _) (endOk_shift hpn hend))
    · cases hf
  | toSucc d w hw hg hop hpn pb _ ih =>
    intro sound hf hm hend
    simp only [checkKWith] at hf
    split at hf
    · rename_i x c' r heq
      have hm' := hm.of_stk heq
      obtain ⟨hmr, hc⟩ := matches_popBurn hm' pb
      simp only [Bool.and_eq_true, jumps_succ hw hc, Bool.false_or] at hf
      obtain ⟨t, -, hle, hck⟩ := entriesKWith_entry hent hf.1 hg
      exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
        (ih (sound.next hpn) hck ((hmr.of_le hle).app _) (endOk_shift hpn hend))
    · cases hf
  | last hop _ hpn _ =>
    intro _ _ _ _
    exact storeKeysOk_last hpn (keyOk_of_getOp hop (by intro h; cases h) (by intro h; cases h))
  | cut hop hpn =>
    intro sound hf hm _
    exact storeKeysOk_last hpn (keyOk_cut hop hf hm)
  | @next nd nx n f endN hAt hrun hpn _ _ ih =>
    intro sound hf hm hend
    simp only [checkKWith, Bool.and_eq_true] at hf
    obtain ⟨hok, hf⟩ := hf
    split at hf
    · rename_i a' hk
      have hAt' : nd.start.context.code.getOp nd.start.pc = some (.next n) := hAt
      have hnx := ih (sound.next hpn) hf (by rw [nodePre_of_getOp hAt']; exact sound hk hm hrun)
        (endOk_shift hpn hend)
      exact StoreKeysOk.cons hpn (keyOk_next hAt' hok hm) hnx
    · cases hf
  | dest hop hpn hb _ ih =>
    intro sound hf hm hend
    simp only [checkKWith] at hf
    exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
      (ih (sound.next hpn) hf ((hm.congr hb.stack_eq (fun j => by rw [hb.memory_eq])).app _) (endOk_shift hpn hend))
  | jump d hg hop hpn pb _ ih =>
    intro sound hf hm hend
    simp only [checkKWith] at hf
    split at hf
    · rename_i x r heq
      have hm' := hm.of_stk heq
      obtain ⟨t, -, hle, hck⟩ := entriesKWith_entry hent hf hg
      exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
        (ih (sound.next hpn) hck (((matches_popBurn1 hm' pb).of_le hle).app _) (endOk_shift hpn hend))
    · cases hf
  | ret d hop hpn _ =>
    intro _ _ _ hend
    have h := hend _ rfl [_] (by rw [spine_of_parentNext_some hpn]; rfl)
    exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
      (by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using h)
  | callHalt d hg hop hpn pb _ ih =>
    intro sound hf hm _
    simp only [checkKWith] at hf
    split at hf
    · rename_i x r e heq _
      have hm' := hm.of_stk heq
      simp only [Bool.and_eq_true] at hf
      obtain ⟨t, -, hle, hck⟩ := entriesKWith_entry hent hf.1 hg
      exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
        (ih (sound.next hpn) hck (((matches_popBurn1 hm' pb).of_le hle).app _) (fun _ h => by cases h))
    · cases hf
  | @callRet nd nx mid k e f g endN d he hg hop hpn pb sub hstk _ ih1 ih2 =>
    intro sound hf hm hend
    simp only [checkKWith] at hf
    split at hf
    · rename_i x r e' heq he'
      rw [he] at he'
      obtain ⟨rfl⟩ := Option.some.inj he'
      have hm' := hm.of_stk heq
      simp only [Bool.and_eq_true] at hf
      obtain ⟨t, -, hle, hck⟩ := entriesKWith_entry hent hf.1 hg
      have hnx := matches_popBurn1 hm' pb
      have hmid : KState.Matches B H
          ⟨List.replicate e.rets .top ++ r.drop e.frame.length, .top, .top⟩ mid.start.state := by
        obtain ⟨⟨S, base, hs, hfr⟩, -, -⟩ := hnx
        obtain ⟨S1, hS1, hmids⟩ := hstk
        obtain ⟨S', base', he2, hf2⟩ := forall₂_drop_append e.frame.length hfr (base := base)
        refine ⟨⟨S1 ++ S', base', by rw [hmids, hs, he2, List.append_assoc], ?_⟩, trivial,
          trivial⟩
        refine List.rel_append ?_ hf2
        rw [← hS1]
        clear hs hmids
        clear hS1
        induction S1 with
        | nil => exact .nil
        | cons _ _ ih => exact .cons trivial ih
      exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
        (ih1 (sound.next hpn) hck ((hnx.of_le hle).app _) (fun m hm2 P hP => by
          obtain ⟨rfl⟩ := Option.some.inj hm2
          refine ih2 (by rw [sub.end_context.1]; exact sound.next hpn) hf.2 ((hmid.app _).app _) (fun mid2 he2 Q hQ => ?_)
          have h := hend mid2 he2 (nd :: (P ++ Q))
            (by rw [spine_of_parentNext_some hpn, hP, hQ]; simp only [List.cons_append, List.append_assoc])
          simpa only [List.flatMap_cons, List.flatMap_append, List.append_assoc] using h))
    · cases hf
  | @pcAt nd nx p f endN hAt hrun hpn _ _ _ ih =>
    intro sound hf hm hend
    simp only [checkKWith] at hf
    have hold := nodeRun_shape (n := .plain .pc) (sh := .pops 0 true) rfl (fun _ h => by cases h)
      (NodeRun.of_nextOpRun hrun)
    have hmem := NextOp.Run.byteEq_of_preservesMem (n := .plain .pc) rfl hrun
    obtain ⟨⟨S, base, hs, hfa⟩, h0, h1⟩ := hm
    obtain ⟨args, rest, hb, hl, w, hw⟩ := hold
    rw [List.length_eq_zero_iff] at hl
    subst hl
    have hm' : KState.Matches B H ⟨.top :: a.stk, a.m0, a.m1⟩ nx.start.state :=
      ⟨⟨_ :: S, base, by rw [hw, ← List.nil_append rest, ← hb, hs]; rfl, .cons trivial hfa⟩,
        by rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hmem j)]; exact h0,
        by rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hmem j)]; exact h1⟩
    have hAt' : nd.start.context.code.getOp nd.start.pc = some (Op.next (NextOp.plain .pc)) := hAt
    exact storeKeysOk_cons hAt' (by intro h; cases h) (by intro h; cases h) hpn
      (ih (sound.next hpn) hf (hm'.app _) (endOk_shift hpn hend))

/-- Prefix soundness for the default instruction transfer. -/
theorem SFunc.RunPrefix.keys_of_tree {c : Cert} {ann : List (Option KState)}
    {okS okT : SVal → Bool} {B : U256}
    (hent : entriesK c.prog c.entries ann okS okT = true) :
    ∀ {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node} {a : KState}
      {H : List Bytes},
    SFunc.RunPrefix c nd f endN → checkK c.entries ann okS okT a f = true →
    a.Matches B H nd.start.state →
    (∀ mid, endN = some mid → ∀ P, Frame.Run.spine nd.run = P ++ Frame.Run.spine mid.run →
      StoreKeysOk B (H ++ P.flatMap nodePre) okS okT mid) →
    StoreKeysOk B H okS okT nd := by
  intro nd f endN a H hs
  exact SFunc.RunPrefix.keys_of_treeWith (transfer := kNext) hent hs
    (fun hk hm run => kNext_sound hk hm run)

/-- The stopping-run specialization retains the same preimage history. -/
theorem SFunc.RunSpine.keys_of_tree {c : Cert} {ann : List (Option KState)}
    {okS okT : SVal → Bool} {B : U256}
    (hent : entriesK c.prog c.entries ann okS okT = true) :
    ∀ {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node} {a : KState}
      {H : List Bytes},
    SFunc.RunSpine c nd f endN → checkK c.entries ann okS okT a f = true →
    a.Matches B H nd.start.state →
    (∀ mid, endN = some mid → ∀ P, Frame.Run.spine nd.run = P ++ Frame.Run.spine mid.run →
      StoreKeysOk B (H ++ P.flatMap nodePre) okS okT mid) →
    StoreKeysOk B H okS okT nd := by
  intro nd f endN a H hs
  exact SFunc.RunPrefix.keys_of_tree hent hs.toPrefix

/-! ### Peeling a hand-walked prefix -/

theorem StoreKeysOk.of_next {c : Cert} {B : U256} {H : List Bytes} {okS okT : SVal → Bool}
    {nd : Frame.Run.Node} {n : NextOp} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine c nd (.next n f) endN) (hn : n ≠ .plain .sstore) (ht : n ≠ .plain .tstore)
    (k : ∀ nx, NextOp.Run nd.start.context nd.start.state n nx.start.state →
      nx.start.context = nd.start.context → SFunc.RunSpine c nx f endN →
      StoreKeysOk B (H ++ nodePre nd) okS okT nx) :
    StoreKeysOk B H okS okT nd := by
  cases hs with
  | next hAt hrun hpn _ hs' =>
    exact storeKeysOk_cons hAt (fun h => hn (Op.next.inj h)) (fun h => ht (Op.next.inj h)) hpn
      (k _ hrun (parentNext_context hpn).1 hs')

theorem StoreKeysOk.of_dest {c : Cert} {B : U256} {H : List Bytes} {okS okT : SVal → Bool}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine c nd (.dest f) endN)
    (k : ∀ nx, Burn nd.start.state nx.start.state → nx.start.context = nd.start.context →
      SFunc.RunSpine c nx f endN → StoreKeysOk B (H ++ nodePre nd) okS okT nx) :
    StoreKeysOk B H okS okT nd := by
  cases hs with
  | dest hop hpn hb hs' =>
    exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
      (k _ hb (parentNext_context hpn).1 hs')

theorem StoreKeysOk.of_branch {c : Cert} {B : U256} {H : List Bytes} {okS okT : SVal → Bool}
    {nd : Frame.Run.Node} {f g : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine c nd (.branch f g) endN)
    (kz : ∀ nx d, PopBurn [d, 0] nd.start.state nx.start.state →
      nx.start.context = nd.start.context → SFunc.RunSpine c nx f endN →
      StoreKeysOk B (H ++ nodePre nd) okS okT nx)
    (knz : ∀ nx d w, w ≠ 0 → PopBurn [d, w] nd.start.state nx.start.state →
      nx.start.context = nd.start.context → SFunc.RunSpine c nx g endN →
      StoreKeysOk B (H ++ nodePre nd) okS okT nx) :
    StoreKeysOk B H okS okT nd := by
  cases hs with
  | zero d hop hpn pb hs' =>
    exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
      (kz _ d pb (parentNext_context hpn).1 hs')
  | succ d w hw hop hpn pb hs' =>
    exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
      (knz _ d w hw pb (parentNext_context hpn).1 hs')

/-! ### What a step keeps of the transient storage -/

/-- Only `TSTORE` is in the transient-store family. -/
theorem plainOp_family_transient {op : PlainOp} (h : PlainOp.family op = .store .transient) :
    op = .tstore := by
  cases op <;> simp only [PlainOp.family, reduceCtorEq, Family.store.injEq] at h ⊢

/-- A successful step of any family but the transient store keeps the transient storage. -/
theorem family_run_transient {f : Family} {x : Frame.Running} {s' : Frame.State}
    (hf : f ≠ .store .transient) (h : f.step x = .ok s') :
    s'.world.transientStorage = x.state.world.transientStorage := by
  cases f with
  | word row => obtain ⟨m, -, rfl⟩ := liftMachine_ok h; rfl
  | shuffle row => obtain ⟨m, -, rfl⟩ := liftMachine_ok h; rfl
  | memory row => obtain ⟨m, -, rfl⟩ := liftMachine_ok h; rfl
  | log row =>
    have hk := Frame.State.liftLog_keeps x.state (row.step x.context x.state.machine)
    change x.state.liftLog (row.step x.context x.state.machine) = .ok s' at h
    rw [h] at hk
    exact congrArg World.transientStorage hk.1
  | read row =>
    have hk := Frame.State.liftRead_keeps x.context.block.rules
      (row.step x.context.block.rules x.context x.state.readView) x.state
    change x.state.liftRead x.context.block.rules
      (row.step x.context.block.rules x.context x.state.readView) = .ok s' at h
    simp only [h] at hk
    exact congrArg World.transientStorage hk.1
  | store kind =>
    cases kind with
    | transient => exact absurd rfl hf
    | persistent =>
      simp only [Family.step, Frame.State.liftStore] at h
      split at h
      · cases h
      · rename_i m touch hs
        cases h
        obtain ⟨key, v, _, -, -, -, -, -, -, -, -, rfl⟩ := SstoreRow.step_ok hs
        exact Frame.State.applyStoreTouch_transientStorage_ne_transient _ _
          (fun _ _ h => by cases h) _

/-- **A non-message step other than `TSTORE` keeps the transient storage.** -/
theorem NextOp.Run.transient_eq {ctx : CallContext} {s s' : Frame.State} {n : NextOp}
    (hn : ∀ x, n ≠ .message x) (ht : n ≠ .plain .tstore) (run : NextOp.Run ctx s n s') :
    s'.world.transientStorage = s.world.transientStorage := by
  cases NodeRun.of_nextOpRun run with
  | next pc h =>
    obtain ⟨f, hf, heq⟩ := NextOp.step_family hn ⟨pc, ctx, s⟩
    rw [heq] at h
    obtain ⟨hrun, -⟩ := ofHalt_next h
    refine family_run_transient (fun hfe => ht ?_) hrun
    subst hfe
    cases n with
    | plain op =>
      simp only [NextOp.family?, Option.some.injEq] at hf
      rw [plainOp_family_transient hf]
    | message x => exact absurd rfl (hn x)
    | _ => simp only [NextOp.family?, Option.some.injEq, reduceCtorEq] at hf
  | callDone pc hs =>
    obtain ⟨f, -, heq⟩ := NextOp.step_family hn ⟨pc, ctx, s⟩
    rw [heq] at hs; exact absurd hs ofHalt_ne_spawn
  | callRan pc hs =>
    obtain ⟨f, -, heq⟩ := NextOp.step_family hn ⟨pc, ctx, s⟩
    rw [heq] at hs; exact absurd hs ofHalt_ne_spawn

/-- `REVERT` never finishes its frame. -/
theorem revert_not_finished {ctx : CallContext} {s : Frame.State} {ex : Frame.Exit}
    (h : HaltOp.step ctx s .revert = .ok ex) : Frame.rawFinished (.ok ex) = false := by
  simp only [HaltOp.step, Frame.Exit.catchHalt] at h
  split at h
  · cases h; rfl
  · rename_i r hr
    subst h
    revert hr
    generalize s.popToNat = a
    cases a with
    | error e => intro h; cases h
    | ok p =>
      intro h
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h; rfl

/-! ### A lock flag: the checker of one constant transient word

`checkL` runs the same abstraction alongside two bits about the frame's recipient `R`'s
transient word at a constant slot `K` (a lock flag): `lk`, the word is zero; `same`, it is the
value it had when the current internal function was entered. A `TSTORE` at the constant key `K`
sets `lk` from its value; one at another constant key keeps both; any other `TSTORE` clears both.
A `TLOAD` of `K` while `lk` reads zero, and `ISZERO` folds a constant, so that a function guarded by
"revert unless unlocked" is pruned. A message (a call) keeps `lk` (the caller's hypothesis
`CallsKeep`: a call started with the word zero returns with it zero) and keeps `same` only while
`lk`. Every finishing leaf (`STOP`, `RETURN`) needs `lk`; every internal return needs `same`, so a
call keeps both bits. `SFunc.RunSpine.lock_of_tree` is its soundness. -/

/-- The recipient `R`'s transient word at `K`. -/
def flagOf (R : Address) (K : U256) (s : Frame.State) : U256 :=
  (s.world.transientStorage.getD R .empty).get K

structure LState : Type where
  k : KState
  lk : Bool
  same : Bool
deriving DecidableEq

/-- `lk`: the flag is zero; `same`: it is `f0`, its value at the current function's entry. -/
def LState.Matches (R : Address) (K f0 : U256) (a : LState) (s : Frame.State) : Prop :=
  (∃ H, a.k.Matches 0 H s) ∧ (a.lk = true → flagOf R K s = 0) ∧
    (a.same = true → flagOf R K s = f0)

def LState.le (a t : LState) : Bool := a.k.le t.k && (!t.lk || a.lk) && (!t.same || a.same)

theorem LState.Matches.of_le {R : Address} {K f0 : U256} {a t : LState} {s : Frame.State}
    (h : a.le t = true) (hm : a.Matches R K f0 s) : t.Matches R K f0 s := by
  simp only [LState.le, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hk, hl⟩, hs⟩ := h
  obtain ⟨⟨H, hkm⟩, hl', hs'⟩ := hm
  refine ⟨⟨H, hkm.of_le hk⟩, fun ht => ?_, fun ht => ?_⟩
  · rcases hl with hl | hl
    · rw [hl] at ht; cases ht
    · exact hl' hl
  · rcases hs with hs | hs
    · rw [hs] at ht; cases ht
    · exact hs' hs

/-- A constant other than `K`. -/
def SVal.isConstNe (K : U256) : SVal → Bool
  | .const c => c != K
  | _ => false

/-- Replace the top word's description. -/
def KState.setHead (v : SVal) : KState → KState
  | ⟨_ :: r, m0, m1⟩ => ⟨v :: r, m0, m1⟩
  | a => a

theorem KState.Matches.setHead {B w : U256} {H : List Bytes} {a : KState} {s : Frame.State}
    {v : SVal} {rest : List U256} (hm : a.Matches B H s) (hs : s.stack = w :: rest)
    (hv : v.Matches B H w) : (a.setHead v).Matches B H s := by
  obtain ⟨⟨S, base, hsb, hf⟩, h0, h1⟩ := hm
  rcases a with ⟨stk, m0, m1⟩
  cases hf with
  | nil => exact ⟨⟨[], base, hsb, .nil⟩, h0, h1⟩
  | @cons x y xs ys hxy hr =>
    have hy : y = w := by rw [hsb] at hs; exact (List.cons.inj hs).1
    subst hy
    exact ⟨⟨_, base, hsb, .cons hv hr⟩, h0, h1⟩

/-- The abstract effect of one non-jump instruction on the flag's bits. -/
def lNext (K : U256) (n : NextOp) (a : LState) : Option LState :=
  match n with
  | .plain .tstore =>
    match a.k.stk with
    | key :: v :: _ => (kNext n a.k).map fun k' =>
      ⟨k', (key == .const K && v == .const 0) || (key.isConstNe K && a.lk), key.isConstNe K && a.same⟩
    | _ => none
  | .plain .tload =>
    match a.k.stk with
    | key :: _ => (kNext n a.k).map fun k' =>
      ⟨if key == .const K && a.lk then k'.setHead (.const 0) else k', a.lk, a.same⟩
    | _ => none
  | .plain .iszero =>
    match a.k.stk with
    | .const v :: _ => (kNext n a.k).map fun k' => ⟨k'.setHead (.const (U256.eqCheck v 0)), a.lk, a.same⟩
    | _ => (kNext n a.k).map fun k' => ⟨k', a.lk, a.same⟩
  | .message _ => (kNext n a.k).map fun k' => ⟨k', a.lk, a.lk && a.same⟩
  | n => (kNext n a.k).map fun k' => ⟨k', a.lk, a.same⟩

/-- A jump or call target is annotated and its annotation admits the state. -/
def targetL (ann : List (Option LState)) (k : Nat) (a : LState) : Bool :=
  match ann[k]? with
  | some (some t) => a.le t
  | _ => false

def checkL (es : List Entry) (ann : List (Option LState)) (K : U256) : LState → SFunc → Bool
  | a, .next n f =>
    match lNext K n a with
    | some a' => checkL es ann K a' f
    | none => false
  | a, .dest f => checkL es ann K a f
  | a, .pcAt _ f => checkL es ann K ⟨⟨.top :: a.k.stk, a.k.m0, a.k.m1⟩, a.lk, a.same⟩ f
  | a, .branch f g =>
    match a.k.stk with
    | _ :: c :: r =>
      (c.jumps? == some true || checkL es ann K ⟨⟨r, a.k.m0, a.k.m1⟩, a.lk, a.same⟩ f) &&
        (c.jumps? == some false || checkL es ann K ⟨⟨r, a.k.m0, a.k.m1⟩, a.lk, a.same⟩ g)
    | _ => false
  | a, .branchTo f k =>
    match a.k.stk with
    | _ :: c :: r =>
      (c.jumps? == some false || targetL ann k ⟨⟨r, a.k.m0, a.k.m1⟩, a.lk, a.same⟩) &&
        (c.jumps? == some true || checkL es ann K ⟨⟨r, a.k.m0, a.k.m1⟩, a.lk, a.same⟩ f)
    | _ => false
  | a, .jump k =>
    match a.k.stk with
    | _ :: r => targetL ann k ⟨⟨r, a.k.m0, a.k.m1⟩, a.lk, a.same⟩
    | [] => false
  | a, .callNext k f =>
    match a.k.stk, es[k]? with
    | _ :: r, some e =>
      targetL ann k ⟨⟨r, a.k.m0, a.k.m1⟩, a.lk, true⟩ &&
        checkL es ann K ⟨⟨List.replicate e.rets .top ++ r.drop e.frame.length, .top, .top⟩,
          a.lk, a.same⟩ f
    | _, _ => false
  | a, .last l => a.lk || l == .revert
  | a, .ret => a.same
  | _, .undefined => true

/-- Every annotated entry's tree checks from its annotation. -/
def entriesL (fs : List SFunc) (es : List Entry) (ann : List (Option LState)) (K : U256) : Bool :=
  (List.range ann.length).all fun k =>
    match ann[k]? with
    | some (some a) =>
      match fs[k]? with
      | some g => checkL es ann K a g
      | none => false
    | _ => true

theorem entriesL_entry {fs : List SFunc} {es : List Entry} {ann : List (Option LState)}
    {K : U256} {k : Nat} {a : LState} {g : SFunc}
    (h : entriesL fs es ann K = true) (ha : targetL ann k a = true) (hg : fs[k]? = some g) :
    ∃ t, a.le t = true ∧ checkL es ann K t g = true := by
  unfold targetL at ha
  split at ha
  · rename_i t ht
    refine ⟨t, ha, ?_⟩
    have hk : k < ann.length := (List.getElem?_eq_some_iff.mp ht).1
    have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
    simp only [ht, hg] at this
    exact this
  · cases ha

/-- Every finishing node (`STOP`, `RETURN`) of `nd`'s spine has the flag zero. -/
def FinLocked (R : Address) (K : U256) (nd : Frame.Run.Node) : Prop :=
  ∀ w ∈ Frame.Run.spine nd.run, w.parentNext = none → Frame.rawFinished w.exit = true →
    flagOf R K w.start.state = 0

/-- Every message (call) node of `nd`'s spine that starts with the flag zero is followed by a node
with the flag zero. -/
def CallsKeep (R : Address) (K : U256) (nd : Frame.Run.Node) : Prop :=
  ∀ w ∈ Frame.Run.spine nd.run,
    (∃ x, w.start.context.code.getOp w.start.pc = some (.next (.message x))) →
    flagOf R K w.start.state = 0 → ∀ nx, w.parentNext = some nx → flagOf R K nx.start.state = 0

theorem FinLocked.cons {R : Address} {K : U256} {nd nx : Frame.Run.Node}
    (hpn : nd.parentNext = some nx) (h : FinLocked R K nx) : FinLocked R K nd := by
  intro w hw hnone hfin
  rw [spine_of_parentNext_some hpn] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · rw [hpn] at hnone; cases hnone
  · exact h w hw hnone hfin

theorem CallsKeep.of_suffix {R : Address} {K : U256} {nd mid : Frame.Run.Node} {P : List Frame.Run.Node}
    (hP : Frame.Run.spine nd.run = P ++ Frame.Run.spine mid.run) (h : CallsKeep R K nd) :
    CallsKeep R K mid :=
  fun w hw => h w (by rw [hP]; exact List.mem_append_right _ hw)

theorem CallsKeep.next {R : Address} {K : U256} {nd nx : Frame.Run.Node}
    (hpn : nd.parentNext = some nx) (h : CallsKeep R K nd) : CallsKeep R K nx :=
  h.of_suffix (P := [nd]) (by rw [spine_of_parentNext_some hpn]; rfl)

private theorem lendShift {R : Address} {K f0 : U256} {nd nx : Frame.Run.Node}
    {endN : Option Frame.Run.Node} (hpn : nd.parentNext = some nx)
    (hend : ∀ mid, endN = some mid → ∀ P, Frame.Run.spine nd.run = P ++ Frame.Run.spine mid.run →
      flagOf R K mid.start.state = f0 → FinLocked R K mid) :
    ∀ mid, endN = some mid → ∀ P, Frame.Run.spine nx.run = P ++ Frame.Run.spine mid.run →
      flagOf R K mid.start.state = f0 → FinLocked R K mid :=
  fun mid hm P hP => hend mid hm (nd :: P) (by rw [spine_of_parentNext_some hpn, hP]; rfl)

private theorem lmatches_popBurn {R : Address} {K f0 : U256} {x c : SVal} {r : List SVal}
    {m0 m1 : SVal} {lk sm : Bool} {d w : U256} {s s' : Frame.State}
    (hm : LState.Matches R K f0 ⟨⟨x :: c :: r, m0, m1⟩, lk, sm⟩ s) (pb : PopBurn [d, w] s s') :
    LState.Matches R K f0 ⟨⟨r, m0, m1⟩, lk, sm⟩ s' ∧ ∃ H, c.Matches 0 H w := by
  obtain ⟨⟨H, hk⟩, hl, hs⟩ := hm
  obtain ⟨hk', hc⟩ := matches_popBurn hk pb
  have hf : flagOf R K s' = flagOf R K s := by unfold flagOf; rw [pb.world_eq]
  exact ⟨⟨⟨H, hk'⟩, fun h => hf.trans (hl h), fun h => hf.trans (hs h)⟩, H, hc⟩

private theorem lmatches_popBurn1 {R : Address} {K f0 : U256} {x : SVal} {r : List SVal}
    {m0 m1 : SVal} {lk sm : Bool} {d : U256} {s s' : Frame.State}
    (hm : LState.Matches R K f0 ⟨⟨x :: r, m0, m1⟩, lk, sm⟩ s) (pb : PopBurn [d] s s') :
    LState.Matches R K f0 ⟨⟨r, m0, m1⟩, lk, sm⟩ s' := by
  obtain ⟨⟨H, hk⟩, hl, hs⟩ := hm
  have hf : flagOf R K s' = flagOf R K s := by unfold flagOf; rw [pb.world_eq]
  exact ⟨⟨H, matches_popBurn1 hk pb⟩, fun h => hf.trans (hl h), fun h => hf.trans (hs h)⟩

private theorem ljumps_zero {c : SVal} (hc : ∃ H, c.Matches 0 H 0) :
    (c.jumps? == some true) = false := by
  obtain ⟨H, hc⟩ := hc; exact jumps_zero hc

private theorem ljumps_succ {w : U256} {c : SVal} (hw : w ≠ 0) (hc : ∃ H, c.Matches 0 H w) :
    (c.jumps? == some false) = false := by
  obtain ⟨H, hc⟩ := hc; exact jumps_succ hw hc

private theorem flag_of_world {R : Address} {K : U256} {s s' : Frame.State}
    (h : s'.world.transientStorage = s.world.transientStorage) : flagOf R K s' = flagOf R K s := by
  unfold flagOf; rw [h]

/-- **One abstract step keeps the flag's bits**, for a step of the recipient `R`'s frame. -/
theorem lNext_sound {R : Address} {K f0 : U256} {ctx : CallContext} {s s' : Frame.State}
    {n : NextOp} {a a' : LState} (hk : lNext K n a = some a') (hm : a.Matches R K f0 s)
    (hR : ctx.recipient = R) (run : NextOp.Run ctx s n s')
    (hcall : (∃ x, n = .message x) → flagOf R K s = 0 → flagOf R K s' = 0) :
    a'.Matches R K f0 s' := by
  obtain ⟨⟨H, hkm⟩, hl, hsm⟩ := hm
  have plain : ∀ k', kNext n a.k = some k' → (∀ x, n ≠ .message x) → n ≠ .plain .tstore →
      LState.Matches R K f0 ⟨k', a.lk, a.same⟩ s' := by
    intro k' hk' hn ht
    have hf := flag_of_world (R := R) (K := K) (NextOp.Run.transient_eq hn ht run)
    exact ⟨⟨_, kNext_sound hk' hkm run⟩, fun h => hf.trans (hl h), fun h => hf.trans (hsm h)⟩
  unfold lNext at hk
  split at hk
  · -- tstore
    split at hk
    · rename_i key v r hstk
      simp only [Option.map_eq_some_iff] at hk
      obtain ⟨k', hk', rfl⟩ := hk
      have hkm' := kNext_sound hk' hkm run
      obtain ⟨u, w, R', base, hs, hu, hw, -⟩ := matches_two (hkm.of_stk hstk).1
      obtain ⟨-, -, -, hset, hne, -⟩ := step_tstore_world hs run
      rw [hR] at hset hne
      refine ⟨⟨_, hkm'⟩, fun h => ?_, fun h => ?_⟩
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨hc, h⟩
        · simp only [SVal.Matches] at hu hw
          subst hu hw
          exact hset
        · cases key with
          | const c =>
            simp only [SVal.isConstNe, bne_iff_ne, ne_eq] at hc
            simp only [SVal.Matches] at hu
            subst hu
            unfold flagOf; rw [hne _ (Ne.symm hc)]; exact hl h
          | _ => simp only [SVal.isConstNe, Bool.false_eq_true] at hc
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hc, h⟩ := h
        cases key with
        | const c =>
          simp only [SVal.isConstNe, bne_iff_ne, ne_eq] at hc
          simp only [SVal.Matches] at hu
          subst hu
          unfold flagOf; rw [hne _ (Ne.symm hc)]; exact hsm h
        | _ => simp only [SVal.isConstNe, Bool.false_eq_true] at hc
    · cases hk
  · -- tload
    split at hk
    · rename_i key r hstk
      simp only [Option.map_eq_some_iff] at hk
      obtain ⟨k', hk', rfl⟩ := hk
      have hkm' := kNext_sound hk' hkm run
      obtain ⟨⟨S, base, hs0, hf0⟩, -, -⟩ := hkm
      rw [hstk] at hf0
      cases hf0 with
      | @cons _ kk _ S' hkk _ =>
        have hs : s.stack = kk :: (S' ++ base) := by rw [hs0]; rfl
        obtain ⟨hst, -, hwld⟩ := step_tload hs run
        have hf := flag_of_world (R := R) (K := K) (s := s) (s' := s') (by rw [hwld])
        refine ⟨⟨H ++ opPre (some (.next (.plain .tload))) s, ?_⟩, fun h => hf.trans (hl h), fun h => hf.trans (hsm h)⟩
        split
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, hlk⟩ := hc
          simp only [SVal.Matches] at hkk
          subst hkk
          refine hkm'.setHead hst ?_
          simp only [SVal.Matches]
          rw [hR]; exact (hl hlk)
        · exact hkm'
    · cases hk
  · -- iszero
    split at hk
    · rename_i v r hstk
      simp only [Option.map_eq_some_iff] at hk
      obtain ⟨k', hk', rfl⟩ := hk
      have hkm' := kNext_sound hk' hkm run
      obtain ⟨⟨S, base, hs0, hf0⟩, -, -⟩ := hkm
      rw [hstk] at hf0
      cases hf0 with
      | @cons _ kk _ S' hkk _ =>
        have hs : s.stack = kk :: (S' ++ base) := by rw [hs0]; rfl
        obtain ⟨hst, -, hwld⟩ := step_unary (f := (U256.eqCheck · 0)) rfl hs run
        have hf := flag_of_world (R := R) (K := K) (s := s) (s' := s') (by rw [hwld])
        refine ⟨⟨_, hkm'.setHead hst ?_⟩, fun h => hf.trans (hl h), fun h => hf.trans (hsm h)⟩
        simp only [SVal.Matches] at hkk ⊢
        rw [hkk]
    · simp only [Option.map_eq_some_iff] at hk
      obtain ⟨k', hk', rfl⟩ := hk
      exact plain k' hk' (fun _ h => by cases h) (by intro h; cases h)
  · -- message
    rename_i x
    simp only [Option.map_eq_some_iff] at hk
    obtain ⟨k', hk', rfl⟩ := hk
    have hkm' := kNext_sound hk' hkm run
    refine ⟨⟨_, hkm'⟩, fun h => hcall ⟨x, rfl⟩ (hl h), fun h => ?_⟩
    simp only [Bool.and_eq_true] at h
    rw [hcall ⟨x, rfl⟩ (hl h.1), ← hl h.1, hsm h.2]
  · -- every other instruction
    rename_i h1 h2 h3 h4
    simp only [Option.map_eq_some_iff] at hk
    obtain ⟨k', hk', rfl⟩ := hk
    exact plain k' hk' (fun x h => h4 x h) h1

/-- **Soundness of the lock-flag checker.** Along the spine of any run of a checked tree of the
recipient `R`'s frame, from a state its abstract state describes (`f0` the flag's value at the
current function's entry), every finishing node has the flag zero, provided every call that starts
with the flag zero returns with it zero (`CallsKeep`); the spine after the tree returns is the
caller's (`hend`), when the flag is back at `f0`. -/
theorem SFunc.RunSpine.lock_of_tree {c : Cert} {ann : List (Option LState)} {R : Address}
    {K : U256} (hent : entriesL c.prog c.entries ann K = true) :
    ∀ {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node} {a : LState} {f0 : U256},
    SFunc.RunSpine c nd f endN → checkL c.entries ann K a f = true →
    nd.start.context.recipient = R → a.Matches R K f0 nd.start.state → CallsKeep R K nd →
    (∀ mid, endN = some mid → ∀ P, Frame.Run.spine nd.run = P ++ Frame.Run.spine mid.run →
      flagOf R K mid.start.state = f0 → FinLocked R K mid) →
    FinLocked R K nd := by
  intro nd f endN a f0 hs
  induction hs generalizing a f0 with
  | zero d hop hpn pb _ ih =>
    intro hf hR hm hc hend
    simp only [checkL] at hf
    split at hf
    · rename_i x c' r heq
      obtain ⟨hmr, hcw⟩ := lmatches_popBurn (by rw [← heq]; exact hm) pb
      simp only [Bool.and_eq_true, ljumps_zero hcw, Bool.false_or] at hf
      exact FinLocked.cons hpn (ih hf.1 (by rw [(parentNext_context hpn).1]; exact hR) hmr
        (hc.next hpn) (lendShift hpn hend))
    · cases hf
  | succ d w hw hop hpn pb _ ih =>
    intro hf hR hm hc hend
    simp only [checkL] at hf
    split at hf
    · rename_i x c' r heq
      obtain ⟨hmr, hcw⟩ := lmatches_popBurn (by rw [← heq]; exact hm) pb
      simp only [Bool.and_eq_true, ljumps_succ hw hcw, Bool.false_or] at hf
      exact FinLocked.cons hpn (ih hf.2 (by rw [(parentNext_context hpn).1]; exact hR) hmr
        (hc.next hpn) (lendShift hpn hend))
    · cases hf
  | toZero d hop hpn pb _ ih =>
    intro hf hR hm hc hend
    simp only [checkL] at hf
    split at hf
    · rename_i x c' r heq
      obtain ⟨hmr, hcw⟩ := lmatches_popBurn (by rw [← heq]; exact hm) pb
      simp only [Bool.and_eq_true, ljumps_zero hcw, Bool.false_or] at hf
      exact FinLocked.cons hpn (ih hf.2 (by rw [(parentNext_context hpn).1]; exact hR) hmr
        (hc.next hpn) (lendShift hpn hend))
    · cases hf
  | toSucc d w hw hg hop hpn pb _ ih =>
    intro hf hR hm hc hend
    simp only [checkL] at hf
    split at hf
    · rename_i x c' r heq
      obtain ⟨hmr, hcw⟩ := lmatches_popBurn (by rw [← heq]; exact hm) pb
      simp only [Bool.and_eq_true, ljumps_succ hw hcw, Bool.false_or] at hf
      obtain ⟨t, hle, hck⟩ := entriesL_entry hent hf.1 hg
      exact FinLocked.cons hpn (ih hck (by rw [(parentNext_context hpn).1]; exact hR)
        (hmr.of_le hle) (hc.next hpn) (lendShift hpn hend))
    · cases hf
  | last hop hrun hpn hex =>
    intro hf _ hm _ _ w hw _ hfin
    rw [spine_of_parentNext_none hpn, List.mem_singleton] at hw
    subst hw
    simp only [checkL, Bool.or_eq_true, beq_iff_eq] at hf
    rcases hf with hlk | rfl
    · exact hm.2.1 hlk
    · rw [hex, revert_not_finished hrun] at hfin; cases hfin
  | @next nd nx n f endN hAt hrun hpn _ _ ih =>
    intro hf hR hm hc hend
    simp only [checkL] at hf
    split at hf
    · rename_i a' hk
      have hAt' : nd.start.context.code.getOp nd.start.pc = some (.next n) := hAt
      have hm' := lNext_sound hk hm hR hrun (fun ⟨x, hx⟩ h0 =>
        hc nd (spine_self_mem nd) ⟨x, by rw [hAt', hx]⟩ h0 nx hpn)
      exact FinLocked.cons hpn (ih hf (by rw [(parentNext_context hpn).1]; exact hR) hm'
        (hc.next hpn) (lendShift hpn hend))
    · cases hf
  | @dest nd nx f endN hop hpn hb _ ih =>
    intro hf hR hm hc hend
    simp only [checkL] at hf
    obtain ⟨⟨H, hk⟩, hl, hsm⟩ := hm
    have hfl : flagOf R K nx.start.state = flagOf R K nd.start.state := by
      unfold flagOf; rw [hb.world_eq]
    exact FinLocked.cons hpn (ih hf (by rw [(parentNext_context hpn).1]; exact hR)
      ⟨⟨H, hk.congr hb.stack_eq (fun j => by rw [hb.memory_eq])⟩, fun h => hfl.trans (hl h),
        fun h => hfl.trans (hsm h)⟩ (hc.next hpn) (lendShift hpn hend))
  | jump d hg hop hpn pb _ ih =>
    intro hf hR hm hc hend
    simp only [checkL] at hf
    split at hf
    · rename_i x r heq
      obtain ⟨t, hle, hck⟩ := entriesL_entry hent hf hg
      exact FinLocked.cons hpn (ih hck (by rw [(parentNext_context hpn).1]; exact hR)
        ((lmatches_popBurn1 (by rw [← heq]; exact hm) pb).of_le hle) (hc.next hpn)
        (lendShift hpn hend))
    · cases hf
  | @ret nd nx d hop hpn pb =>
    intro hf _ hm _ hend
    simp only [checkL] at hf
    have hfl : flagOf R K nx.start.state = flagOf R K nd.start.state := by
      unfold flagOf; rw [pb.world_eq]
    exact FinLocked.cons hpn (hend _ rfl [nd] (by rw [spine_of_parentNext_some hpn]; rfl)
      (hfl.trans (hm.2.2 hf)))
  | @callHalt nd nx k f g d hg hop hpn pb _ ih =>
    intro hf hR hm hc _
    simp only [checkL] at hf
    split at hf
    · rename_i x r e heq _
      simp only [Bool.and_eq_true] at hf
      obtain ⟨t, hle, hck⟩ := entriesL_entry hent hf.1 hg
      have hnx := lmatches_popBurn1 (by rw [← heq]; exact hm) pb
      have hnx' : LState.Matches R K (flagOf R K nx.start.state)
          ⟨⟨r, a.k.m0, a.k.m1⟩, a.lk, true⟩ nx.start.state :=
        ⟨hnx.1, hnx.2.1, fun _ => rfl⟩
      exact FinLocked.cons hpn (ih hck (by rw [(parentNext_context hpn).1]; exact hR)
        (hnx'.of_le hle) (hc.next hpn) (fun _ h => by cases h))
    · cases hf
  | @callRet nd nx mid k e f g endN d he hg hop hpn pb hsg hstk _ ih1 ih2 =>
    intro hf hR hm hc hend
    simp only [checkL] at hf
    split at hf
    · rename_i x r e' heq he'
      rw [he] at he'
      obtain ⟨rfl⟩ := Option.some.inj he'
      simp only [Bool.and_eq_true] at hf
      obtain ⟨t, hle, hck⟩ := entriesL_entry hent hf.1 hg
      have hnx := lmatches_popBurn1 (by rw [← heq]; exact hm) pb
      have hfl : flagOf R K nx.start.state = flagOf R K nd.start.state := by
        unfold flagOf; rw [pb.world_eq]
      have hnx' : LState.Matches R K (flagOf R K nx.start.state)
          ⟨⟨r, a.k.m0, a.k.m1⟩, a.lk, true⟩ nx.start.state :=
        ⟨hnx.1, hnx.2.1, fun _ => rfl⟩
      have hRnx : nx.start.context.recipient = R := by rw [(parentNext_context hpn).1]; exact hR
      exact FinLocked.cons hpn (ih1 hck hRnx (hnx'.of_le hle) (hc.next hpn)
        (fun m hm2 P hP hfm => by
          obtain ⟨rfl⟩ := Option.some.inj hm2
          have hmid : LState.Matches R K f0
              ⟨⟨List.replicate e.rets .top ++ r.drop e.frame.length, .top, .top⟩, a.lk, a.same⟩
              mid.start.state := by
            obtain ⟨⟨H, ⟨S, base, hs, hfr⟩, -, -⟩, -, -⟩ := hnx
            obtain ⟨S1, hS1, hmids⟩ := hstk
            obtain ⟨S', base', he2, hf2⟩ := forall₂_drop_append e.frame.length hfr (base := base)
            refine ⟨⟨H, ⟨S1 ++ S', base', by rw [hmids, hs, he2, List.append_assoc], ?_⟩, trivial,
              trivial⟩, fun h => ?_, fun h => ?_⟩
            · refine List.rel_append ?_ hf2
              rw [← hS1]
              clear hs hmids hS1
              induction S1 with
              | nil => exact .nil
              | cons _ _ ih => exact .cons trivial ih
            · rw [hfm, hfl]; exact hm.2.1 h
            · rw [hfm, hfl]; exact hm.2.2 h
          refine ih2 hf.2 (by rw [hsg.end_context.1]; exact hRnx) hmid
            ((hc.next hpn).of_suffix hP) (fun mid2 he2 Q hQ => ?_)
          exact hend mid2 he2 (nd :: (P ++ Q))
            (by rw [spine_of_parentNext_some hpn, hP, hQ]; simp only [List.cons_append, List.append_assoc])))
    · cases hf
  | @pcAt nd nx p f endN hAt hrun hpn _ _ _ ih =>
    intro hf hR hm hc hend
    simp only [checkL] at hf
    have hold := nodeRun_shape (n := .plain .pc) (sh := .pops 0 true) rfl (fun _ h => by cases h)
      (NodeRun.of_nextOpRun hrun)
    have hmem := NextOp.Run.byteEq_of_preservesMem (n := .plain .pc) rfl hrun
    have hfl := flag_of_world (R := R) (K := K)
      (NextOp.Run.transient_eq (fun _ h => by cases h) (by intro h; cases h) hrun)
    obtain ⟨⟨H, ⟨S, base, hs, hfa⟩, h0, h1⟩, hl, hsm⟩ := hm
    obtain ⟨args, rest, hb, hlen, w, hw⟩ := hold
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    have hm' : LState.Matches R K f0 ⟨⟨.top :: a.k.stk, a.k.m0, a.k.m1⟩, a.lk, a.same⟩
        nx.start.state :=
      ⟨⟨H, ⟨_ :: S, base, by rw [hw, ← List.nil_append rest, ← hb, hs]; rfl, .cons trivial hfa⟩,
        by rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hmem j)]; exact h0,
        by rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hmem j)]; exact h1⟩,
        fun h => hfl.trans (hl h), fun h => hfl.trans (hsm h)⟩
    exact FinLocked.cons hpn (ih hf (by rw [(parentNext_context hpn).1]; exact hR) hm'
      (hc.next hpn) (lendShift hpn hend))

end Blanc.Lift.Keys
