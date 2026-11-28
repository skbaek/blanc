import Blanc.Lift.Store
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
certificate. `SFunc.RunSpine.keys_of_tree` says that along the spine of any run of a checked
tree, every in-frame `SSTORE` and `TSTORE` pops a key that matches a symbolic word the checker
accepted (`okS`, `okT`). The run is any `SFunc.RunSpine` (`lift_sound_spine`), so the statement
covers every store a kept frame executes, whether or not it changes the word (J10). Which words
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
deriving DecidableEq

/-- What a symbolic word says of a concrete word, `B` being the ghost base. -/
def SVal.Matches (B : U256) : SVal → U256 → Prop
  | .top, _ => True
  | .const v, w => w = v
  | .base c, w => w = B + c
  | .andc a m, w => ∃ x, SVal.Matches B a x ∧ w = x &&& m
  | .sext a b, w => ∃ x, SVal.Matches B a x ∧ w = U256.signextend b x
  | .hash a b d, w => ∃ x y, SVal.Matches B a x ∧ SVal.Matches B b y ∧ w = keccakTwoWords x y + d

/-- `a` says at least what `b` says. -/
def SVal.le (a b : SVal) : Bool := b == .top || a == b

theorem SVal.Matches.of_le {B w : U256} {a b : SVal} (h : a.le b = true) (hm : a.Matches B w) :
    b.Matches B w := by
  unfold SVal.le at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [beq_iff_eq.mp h]; trivial
  · rw [← beq_iff_eq.mp h]; exact hm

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

theorem addV_sound {B u v : U256} {x y : SVal} (hx : x.Matches B u) (hy : y.Matches B v) :
    (addV x y).Matches B (u + v) := by
  unfold addV
  split <;> simp only [SVal.Matches] at hx hy ⊢
  · rw [hx, hy]
  · rw [hx, hy, U256.add_assoc]
  · rw [hx, hy, U256.add_comm, U256.add_assoc]
  · obtain ⟨x, y, h1, h2, rfl⟩ := hx
    exact ⟨x, y, h1, h2, by rw [hy, U256.add_assoc]⟩
  · obtain ⟨x, y, h1, h2, rfl⟩ := hy
    exact ⟨x, y, h1, h2, by rw [hx, U256.add_comm, U256.add_assoc]⟩

/-- `AND` of the top two words, `x` on top. -/
def andV : SVal → SVal → SVal
  | .const x, .const y => .const (x &&& y)
  | .const m, a => .andc a m
  | a, .const m => .andc a m
  | _, _ => .top

theorem andV_sound {B u v : U256} {x y : SVal} (hx : x.Matches B u) (hy : y.Matches B v) :
    (andV x y).Matches B (U256.and u v) := by
  change (andV x y).Matches B (u &&& v)
  unfold andV
  split
  · simp only [SVal.Matches] at hx hy ⊢; rw [hx, hy]
  · simp only [SVal.Matches] at hx ⊢; exact ⟨v, hy, by rw [hx, U256.and_comm]⟩
  · simp only [SVal.Matches] at hy ⊢; exact ⟨u, hx, by rw [hy]⟩
  · trivial

/-- `EQ` of the top two words: decided when both are known. -/
def eqV : SVal → SVal → SVal
  | .const x, .const y => .const (U256.eqCheck x y)
  | _, _ => .top

theorem eqV_sound {B u v : U256} {x y : SVal} (hx : x.Matches B u) (hy : y.Matches B v) :
    (eqV x y).Matches B (U256.eqCheck u v) := by
  unfold eqV
  split
  · simp only [SVal.Matches] at hx hy ⊢; rw [hx, hy]
  · trivial

/-- `SIGNEXTEND` with the byte index `x` on top. -/
def sextV : SVal → SVal → SVal
  | .const b, a => .sext a b
  | _, _ => .top

theorem sextV_sound {B u v : U256} {x y : SVal} (hx : x.Matches B u) (hy : y.Matches B v) :
    (sextV x y).Matches B (U256.signextend u v) := by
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
def KState.Matches (B : U256) (a : KState) (s : Frame.State) : Prop :=
  (∃ S base, s.stack = S ++ base ∧ List.Forall₂ (SVal.Matches B) a.stk S) ∧
    a.m0.Matches B (s.memory.wordAt 0) ∧ a.m1.Matches B (s.memory.wordAt 0x20)

/-- The words `t` describes are a prefix of those `a` describes, each no more precise. -/
def stkLe : List SVal → List SVal → Bool
  | _, [] => true
  | x :: a, y :: t => x.le y && stkLe a t
  | [], _ :: _ => false

def KState.le (a t : KState) : Bool := stkLe a.stk t.stk && a.m0.le t.m0 && a.m1.le t.m1

theorem stkLe_sound {B : U256} : ∀ {a t : List SVal} {S base : List U256}, stkLe a t = true →
    List.Forall₂ (SVal.Matches B) a S →
    ∃ S' base', S ++ base = S' ++ base' ∧ List.Forall₂ (SVal.Matches B) t S'
  | _, [], S, base, _, _ => ⟨[], S ++ base, rfl, .nil⟩
  | x :: a, y :: t, _, base, h, .cons hxw hrest => by
    simp only [stkLe, Bool.and_eq_true] at h
    obtain ⟨S', base', he, hm⟩ := stkLe_sound h.2 hrest
    exact ⟨_ :: S', base', by rw [List.cons_append, he]; rfl, .cons (hxw.of_le h.1) hm⟩
  | [], _ :: _, _, _, h, _ => by simp only [stkLe, Bool.false_eq_true] at h

theorem KState.Matches.of_le {B : U256} {a t : KState} {s : Frame.State} (h : a.le t = true)
    (hm : a.Matches B s) : t.Matches B s := by
  simp only [KState.le, Bool.and_eq_true] at h
  obtain ⟨⟨S, base, hs, hf⟩, h0, h1⟩ := hm
  obtain ⟨S', base', he, hf'⟩ := stkLe_sound h.1.1 hf
  exact ⟨⟨S', base', hs.trans he, hf'⟩, h0.of_le h.1.2, h1.of_le h.2⟩

theorem KState.Matches.congr {B : U256} {a : KState} {s s' : Frame.State}
    (hst : s'.stack = s.stack) (hmem : s'.memory.ByteEq s.memory) (hm : a.Matches B s) :
    a.Matches B s' := by
  obtain ⟨⟨S, base, hs, hf⟩, h0, h1⟩ := hm
  have hw : ∀ i, s'.memory.wordAt i = s.memory.wordAt i :=
    fun _ => Memory.wordAt_eq_of_agreeOn (fun j _ _ => hmem j)
  exact ⟨⟨S, base, hst.trans hs, hf⟩, by rw [hw]; exact h0, by rw [hw]; exact h1⟩

theorem KState.Matches.of_stk {B : U256} {a : KState} {l : List SVal} {s : Frame.State}
    (hm : a.Matches B s) (heq : a.stk = l) : KState.Matches B ⟨l, a.m0, a.m1⟩ s := by
  obtain ⟨⟨S, base, hs, hf⟩, h0, h1⟩ := hm
  exact ⟨⟨S, base, hs, heq ▸ hf⟩, h0, h1⟩

/-- Dropping `n` described words keeps the description of what is left. -/
theorem forall₂_drop_append {B : U256} (n : Nat) : ∀ {a : List SVal} {S base : List U256},
    List.Forall₂ (SVal.Matches B) a S →
    ∃ S' base', (S ++ base).drop n = S' ++ base' ∧ List.Forall₂ (SVal.Matches B) (a.drop n) S'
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

theorem forall₂_set' {B : U256} {x : SVal} {w : U256} (hxw : x.Matches B w) :
    ∀ (i : Nat) {a : List SVal} {S : List U256}, List.Forall₂ (SVal.Matches B) a S →
      List.Forall₂ (SVal.Matches B) (a.set i x) (S.set i w)
  | _, [], [], .nil => .nil
  | 0, _ :: _, _ :: _, .cons _ rest => .cons hxw rest
  | i + 1, _ :: _, _ :: _, .cons h rest => .cons h (forall₂_set' hxw i rest)

theorem kShape_sound {B : U256} {sh : Shape} {a a' : List SVal} {S base after : List U256}
    (hk : kShape sh a = some a') (hm : List.Forall₂ (SVal.Matches B) a S)
    (hold : sh.Holds (S ++ base) after) :
    ∃ S', after = S' ++ base ∧ List.Forall₂ (SVal.Matches B) a' S' := by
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
      have hd : List.Forall₂ (SVal.Matches B) (a.drop n) (S.drop n) := List.forall₂_drop n hm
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

private theorem matches_two {B : U256} {x y : SVal} {r : List SVal} {s : Frame.State}
    (hm : ∃ S base, s.stack = S ++ base ∧ List.Forall₂ (SVal.Matches B) (x :: y :: r) S) :
    ∃ u v R base, s.stack = u :: v :: (R ++ base) ∧ x.Matches B u ∧ y.Matches B v ∧
      List.Forall₂ (SVal.Matches B) r R := by
  obtain ⟨S, base, hs, hf⟩ := hm
  cases hf with
  | cons hx hf =>
    cases hf with
    | cons hy hr => exact ⟨_, _, _, base, by rw [hs]; rfl, hx, hy, hr⟩

theorem keccV_sound {B : U256} {o z m0 m1 : SVal} {i sz : U256} {mem : Memory}
    (ho : o.Matches B i) (hz : z.Matches B sz) (h0 : m0.Matches B (mem.wordAt 0))
    (h1 : m1.Matches B (mem.wordAt 0x20)) :
    (keccV o z m0 m1).Matches B (mem.read i.toNat sz.toNat).1.keccak := by
  unfold keccV
  split
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := hc
    simp only [SVal.Matches] at ho hz ⊢
    subst ho hz
    refine ⟨_, _, h0, h1, ?_⟩
    rw [U256.add_zero, keccakTwoWords, keccakBytes]
    have h64 : (Nat.toU256 0x40).toNat = 32 + 32 := by decide
    rw [show (0 : U256).toNat = 0 from rfl, h64, Memory.read_append, Memory.read_wordAt_bytes,
      Memory.read_wordAt_bytes]
  · trivial

theorem mstoreK_sound {B : U256} {o v m0 m1 : SVal} {i x : U256} {mem : Memory}
    (ho : o.Matches B i) (hv : v.Matches B x) (h0 : m0.Matches B (mem.wordAt 0))
    (h1 : m1.Matches B (mem.wordAt 0x20)) :
    (mstoreK o v m0 m1).1.Matches B ((mem.write i.toNat x.toBytes).wordAt 0) ∧
      (mstoreK o v m0 m1).2.Matches B ((mem.write i.toNat x.toBytes).wordAt 0x20) := by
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

/-- **One abstract step is sound**: every successful instruction keeps the description. -/
theorem kNext_sound {B : U256} {ctx : CallContext} {s s' : Frame.State} {n : NextOp}
    {a a' : KState} (hk : kNext n a = some a') (hm : a.Matches B s)
    (run : NextOp.Run ctx s n s') : a'.Matches B s' := by
  obtain ⟨hstk, h0, h1⟩ := hm
  unfold kNext at hk
  split at hk
  · -- push
    rename_i bs hb
    cases hk
    obtain ⟨S, base, hs, hf⟩ := hstk
    have hm' := NextOp.Run.byteEq_of_preservesMem (n := .push bs hb) rfl run
    have hw : ∀ i, s'.memory.wordAt i = s.memory.wordAt i :=
      fun _ => Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)
    refine ⟨⟨_ :: S, base, by rw [nodeRun_push (NodeRun.of_nextOpRun run), hs]; rfl,
      .cons rfl hf⟩, by rw [hw]; exact h0, by rw [hw]; exact h1⟩
  · -- add
    cases hk
    obtain ⟨u, v, R, base, hs, hx, hy, hr⟩ := matches_two hstk
    have hst := nodeRun_binary (f := (· + ·)) rfl hs (NodeRun.of_nextOpRun run)
    have hm' := NextOp.Run.byteEq_of_preservesMem (n := .plain .add) rfl run
    refine ⟨⟨_ :: R, base, hst, .cons (addV_sound hx hy) hr⟩, ?_, ?_⟩
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h0
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h1
  · -- and
    cases hk
    obtain ⟨u, v, R, base, hs, hx, hy, hr⟩ := matches_two hstk
    have hst := nodeRun_binary (f := U256.and) rfl hs (NodeRun.of_nextOpRun run)
    have hm' := NextOp.Run.byteEq_of_preservesMem (n := .plain .and) rfl run
    refine ⟨⟨_ :: R, base, hst, .cons (andV_sound hx hy) hr⟩, ?_, ?_⟩
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h0
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h1
  · -- signextend
    cases hk
    obtain ⟨u, v, R, base, hs, hx, hy, hr⟩ := matches_two hstk
    have hst := nodeRun_binary (f := U256.signextend) rfl hs (NodeRun.of_nextOpRun run)
    have hm' := NextOp.Run.byteEq_of_preservesMem (n := .plain .signextend) rfl run
    refine ⟨⟨_ :: R, base, hst, .cons (sextV_sound hx hy) hr⟩, ?_, ?_⟩
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h0
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h1
  · -- eq
    cases hk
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
    refine ⟨⟨_ :: R, base, hst, .cons (keccV_sound hx hy h0 h1) hr⟩, ?_, ?_⟩
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h0
    · rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hm' j)]; exact h1
  · -- mstore
    cases hk
    obtain ⟨u, v, R, base, hs, hx, hy, hr⟩ := matches_two hstk
    obtain ⟨hst, hmem, -⟩ := step_mstore hs run
    obtain ⟨h0', h1'⟩ := mstoreK_sound hx hy h0 h1
    exact ⟨⟨R, base, hst, hr⟩, by rw [hmem]; exact h0', by rw [hmem]; exact h1'⟩
  · -- every other instruction, by its shape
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

def checkK (es : List Entry) (ann : List (Option KState)) (okS okT : SVal → Bool) :
    KState → SFunc → Bool
  | a, .next n f =>
    storeOk okS okT n a.stk &&
      match kNext n a with
      | some a' => checkK es ann okS okT a' f
      | none => false
  | a, .dest f => checkK es ann okS okT a f
  | a, .pcAt _ f => checkK es ann okS okT ⟨.top :: a.stk, a.m0, a.m1⟩ f
  | a, .branch f g =>
    match a.stk with
    | _ :: c :: r =>
      (c.jumps? == some true || checkK es ann okS okT ⟨r, a.m0, a.m1⟩ f) &&
        (c.jumps? == some false || checkK es ann okS okT ⟨r, a.m0, a.m1⟩ g)
    | _ => false
  | a, .branchTo f k =>
    match a.stk with
    | _ :: c :: r =>
      (c.jumps? == some false || targetOk ann k ⟨r, a.m0, a.m1⟩) &&
        (c.jumps? == some true || checkK es ann okS okT ⟨r, a.m0, a.m1⟩ f)
    | _ => false
  | a, .jump k =>
    match a.stk with
    | _ :: r => targetOk ann k ⟨r, a.m0, a.m1⟩
    | [] => false
  | a, .callNext k f =>
    match a.stk, es[k]? with
    | _ :: r, some e =>
      targetOk ann k ⟨r, a.m0, a.m1⟩ &&
        checkK es ann okS okT ⟨List.replicate e.rets .top ++ r.drop e.frame.length, .top, .top⟩ f
    | _, _ => false
  | _, .last _ => true
  | _, .ret => true
  | _, .undefined => true

/-- Every annotated entry's tree checks from its annotation. -/
def entriesK (fs : List SFunc) (es : List Entry) (ann : List (Option KState))
    (okS okT : SVal → Bool) : Bool :=
  (List.range ann.length).all fun k =>
    match ann[k]? with
    | some (some a) =>
      match fs[k]? with
      | some g => checkK es ann okS okT a g
      | none => false
    | _ => true

theorem entriesK_entry {fs : List SFunc} {es : List Entry} {ann : List (Option KState)}
    {okS okT : SVal → Bool} {k : Nat} {a : KState} {g : SFunc}
    (h : entriesK fs es ann okS okT = true) (ha : targetOk ann k a = true)
    (hg : fs[k]? = some g) :
    ∃ t, ann[k]? = some (some t) ∧ a.le t = true ∧ checkK es ann okS okT t g = true := by
  unfold targetOk at ha
  split at ha
  · rename_i t ht
    refine ⟨t, ht, ha, ?_⟩
    have hk : k < ann.length := (List.getElem?_eq_some_iff.mp ht).1
    have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
    simp only [ht, hg] at this
    exact this
  · cases ha

/-! ### Soundness -/

/-- Every in-frame `SSTORE` and `TSTORE` along `nd`'s spine pops an accepted key. -/
def StoreKeysOk (B : U256) (okS okT : SVal → Bool) (nd : Frame.Run.Node) : Prop :=
  ∀ w ∈ Frame.Run.spine nd.run,
    (w.start.context.code.getOp w.start.pc = some (.next (.plain .sstore)) →
      ∃ v, okS v = true ∧ v.Matches B (w.start.state.stack.headD 0)) ∧
    (w.start.context.code.getOp w.start.pc = some (.next (.plain .tstore)) →
      ∃ v, okT v = true ∧ v.Matches B (w.start.state.stack.headD 0))

theorem storeKeysOk_cons {B : U256} {okS okT : SVal → Bool} {nd nx : Frame.Run.Node}
    {op : Op} (hop : nd.start.context.code.getOp nd.start.pc = some op)
    (hs : op ≠ .next (.plain .sstore)) (ht : op ≠ .next (.plain .tstore))
    (hpn : nd.parentNext = some nx) (hnx : StoreKeysOk B okS okT nx) :
    StoreKeysOk B okS okT nd := by
  intro w hw
  rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
  rcases hw with rfl | hw
  · rw [hop]
    exact ⟨fun h => absurd (Option.some.inj h) hs, fun h => absurd (Option.some.inj h) ht⟩
  · exact hnx w hw

private theorem stack_of_popBurn {xs : List U256} {s s' : Frame.State} (h : PopBurn xs s s') :
    s.stack = xs ++ s'.stack := h.stack_eq

private theorem matches_popBurn {B : U256} {x c : SVal} {r : List SVal} {m0 m1 : SVal}
    {d w : U256} {s s' : Frame.State} (hm : KState.Matches B ⟨x :: c :: r, m0, m1⟩ s)
    (pb : PopBurn [d, w] s s') : KState.Matches B ⟨r, m0, m1⟩ s' ∧ c.Matches B w := by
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

private theorem matches_popBurn1 {B : U256} {x : SVal} {r : List SVal} {m0 m1 : SVal}
    {d : U256} {s s' : Frame.State} (hm : KState.Matches B ⟨x :: r, m0, m1⟩ s)
    (pb : PopBurn [d] s s') : KState.Matches B ⟨r, m0, m1⟩ s' := by
  obtain ⟨⟨S, base, hs, hf⟩, h0, h1⟩ := hm
  have hstk := stack_of_popBurn pb
  have hmem := pb.memory_eq
  cases hf with
  | cons _ hr =>
    rw [hs] at hstk
    simp only [List.cons_append, List.singleton_append, List.cons.injEq] at hstk
    exact ⟨⟨_, base, hstk.2.symm, hr⟩, by rw [hmem]; exact h0, by rw [hmem]; exact h1⟩

private theorem jumps_zero {B : U256} {c : SVal} (hc : c.Matches B 0) :
    (c.jumps? == some true) = false := by
  cases c with
  | const v =>
    simp only [SVal.Matches] at hc
    subst hc
    decide
  | _ => rfl

private theorem jumps_succ {B w : U256} {c : SVal} (hw : w ≠ 0) (hc : c.Matches B w) :
    (c.jumps? == some false) = false := by
  cases c with
  | const v =>
    simp only [SVal.Matches] at hc
    subst hc
    simp only [SVal.jumps?]
    cases h : (w != 0) with
    | false => exact absurd (by simp only [bne_eq_false_iff_eq] at h; exact h) hw
    | true => rfl
  | _ => rfl

/-- **Soundness of the store-key checker.** Along the spine of any run of a checked tree, from a
state its abstract state describes, every `SSTORE` and `TSTORE` pops an accepted key; the spine
after the tree returns is the caller's (`hend`). -/
theorem SFunc.RunSpine.keys_of_tree {c : Cert} {ann : List (Option KState)}
    {okS okT : SVal → Bool} {B : U256}
    (hent : entriesK c.prog c.entries ann okS okT = true) :
    ∀ {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node} {a : KState},
    SFunc.RunSpine c nd f endN → checkK c.entries ann okS okT a f = true →
    a.Matches B nd.start.state →
    (∀ mid, endN = some mid → StoreKeysOk B okS okT mid) → StoreKeysOk B okS okT nd := by
  intro nd f endN a hs
  induction hs generalizing a with
  | zero d hop hpn pb _ ih =>
    intro hf hm hend
    simp only [checkK] at hf
    split at hf
    · rename_i x c' r heq
      have hm' := hm.of_stk heq
      obtain ⟨hmr, hc⟩ := matches_popBurn hm' pb
      simp only [Bool.and_eq_true, jumps_zero hc, Bool.false_or] at hf
      exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
        (ih hf.1 hmr hend)
    · cases hf
  | succ d w hw hop hpn pb _ ih =>
    intro hf hm hend
    simp only [checkK] at hf
    split at hf
    · rename_i x c' r heq
      have hm' := hm.of_stk heq
      obtain ⟨hmr, hc⟩ := matches_popBurn hm' pb
      simp only [Bool.and_eq_true, jumps_succ hw hc, Bool.false_or] at hf
      exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
        (ih hf.2 hmr hend)
    · cases hf
  | toZero d hop hpn pb _ ih =>
    intro hf hm hend
    simp only [checkK] at hf
    split at hf
    · rename_i x c' r heq
      have hm' := hm.of_stk heq
      obtain ⟨hmr, hc⟩ := matches_popBurn hm' pb
      simp only [Bool.and_eq_true, jumps_zero hc, Bool.false_or] at hf
      exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
        (ih hf.2 hmr hend)
    · cases hf
  | toSucc d w hw hg hop hpn pb _ ih =>
    intro hf hm hend
    simp only [checkK] at hf
    split at hf
    · rename_i x c' r heq
      have hm' := hm.of_stk heq
      obtain ⟨hmr, hc⟩ := matches_popBurn hm' pb
      simp only [Bool.and_eq_true, jumps_succ hw hc, Bool.false_or] at hf
      obtain ⟨t, -, hle, hck⟩ := entriesK_entry hent hf.1 hg
      exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
        (ih hck (hmr.of_le hle) hend)
    · cases hf
  | last hop _ hpn _ =>
    intro _ _ _ w hw
    rw [spine_of_parentNext_none hpn, List.mem_singleton] at hw
    subst hw
    have hc : w.start.context.code.getOp w.start.pc = some (.halt _) := hop
    rw [hc]
    exact ⟨fun h => absurd (Option.some.inj h) (by intro h'; cases h'),
      fun h => absurd (Option.some.inj h) (by intro h'; cases h')⟩
  | @next nd nx n f endN hAt hrun hpn _ _ ih =>
    intro hf hm hend
    simp only [checkK, Bool.and_eq_true] at hf
    obtain ⟨hok, hf⟩ := hf
    split at hf
    · rename_i a' hk
      have hnx := ih hf (kNext_sound hk hm hrun) hend
      intro w hw
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
      rcases hw with rfl | hw
      · have hAt' : w.start.context.code.getOp w.start.pc = some (.next n) := hAt
        obtain ⟨⟨S, base, hs, hfa⟩, -, -⟩ := hm
        rw [hAt']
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
      · exact hnx w hw
    · cases hf
  | dest hop hpn hb _ ih =>
    intro hf hm hend
    simp only [checkK] at hf
    exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
      (ih hf (hm.congr hb.stack_eq (fun j => by rw [hb.memory_eq])) hend)
  | jump d hg hop hpn pb _ ih =>
    intro hf hm hend
    simp only [checkK] at hf
    split at hf
    · rename_i x r heq
      have hm' := hm.of_stk heq
      obtain ⟨t, -, hle, hck⟩ := entriesK_entry hent hf hg
      exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
        (ih hck ((matches_popBurn1 hm' pb).of_le hle) hend)
    · cases hf
  | ret d hop hpn _ =>
    intro _ _ hend
    exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn (hend _ rfl)
  | callHalt d hg hop hpn pb _ ih =>
    intro hf hm _
    simp only [checkK] at hf
    split at hf
    · rename_i x r e heq _
      have hm' := hm.of_stk heq
      simp only [Bool.and_eq_true] at hf
      obtain ⟨t, -, hle, hck⟩ := entriesK_entry hent hf.1 hg
      exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
        (ih hck ((matches_popBurn1 hm' pb).of_le hle) (fun _ h => by cases h))
    · cases hf
  | @callRet nd nx mid k e f g endN d he hg hop hpn pb _ hstk _ ih1 ih2 =>
    intro hf hm hend
    simp only [checkK] at hf
    split at hf
    · rename_i x r e' heq he'
      rw [he] at he'
      obtain ⟨rfl⟩ := Option.some.inj he'
      have hm' := hm.of_stk heq
      simp only [Bool.and_eq_true] at hf
      obtain ⟨t, -, hle, hck⟩ := entriesK_entry hent hf.1 hg
      have hnx := matches_popBurn1 hm' pb
      have hmid : KState.Matches B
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
        (ih1 hck (hnx.of_le hle) (fun m hm2 => by
          obtain ⟨rfl⟩ := Option.some.inj hm2
          exact ih2 hf.2 hmid hend))
    · cases hf
  | @pcAt nd nx p f endN hAt hrun hpn _ _ _ ih =>
    intro hf hm hend
    simp only [checkK] at hf
    have hold := nodeRun_shape (n := .plain .pc) (sh := .pops 0 true) rfl (fun _ h => by cases h)
      (NodeRun.of_nextOpRun hrun)
    have hmem := NextOp.Run.byteEq_of_preservesMem (n := .plain .pc) rfl hrun
    obtain ⟨⟨S, base, hs, hfa⟩, h0, h1⟩ := hm
    obtain ⟨args, rest, hb, hl, w, hw⟩ := hold
    rw [List.length_eq_zero_iff] at hl
    subst hl
    have hm' : KState.Matches B ⟨.top :: a.stk, a.m0, a.m1⟩ nx.start.state :=
      ⟨⟨_ :: S, base, by rw [hw, ← List.nil_append rest, ← hb, hs]; rfl, .cons trivial hfa⟩,
        by rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hmem j)]; exact h0,
        by rw [Memory.wordAt_eq_of_agreeOn (fun j _ _ => hmem j)]; exact h1⟩
    have hAt' : nd.start.context.code.getOp nd.start.pc = some (Op.next (NextOp.plain .pc)) := hAt
    exact storeKeysOk_cons hAt' (by intro h; cases h) (by intro h; cases h) hpn (ih hf hm' hend)

/-! ### Peeling a hand-walked prefix -/

theorem StoreKeysOk.of_next {c : Cert} {B : U256} {okS okT : SVal → Bool} {nd : Frame.Run.Node}
    {n : NextOp} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine c nd (.next n f) endN) (hn : n ≠ .plain .sstore) (ht : n ≠ .plain .tstore)
    (k : ∀ nx, NextOp.Run nd.start.context nd.start.state n nx.start.state →
      nx.start.context = nd.start.context → SFunc.RunSpine c nx f endN → StoreKeysOk B okS okT nx) :
    StoreKeysOk B okS okT nd := by
  cases hs with
  | next hAt hrun hpn _ hs' =>
    exact storeKeysOk_cons hAt (fun h => hn (Op.next.inj h)) (fun h => ht (Op.next.inj h)) hpn
      (k _ hrun (parentNext_context hpn).1 hs')

theorem StoreKeysOk.of_dest {c : Cert} {B : U256} {okS okT : SVal → Bool} {nd : Frame.Run.Node}
    {f : SFunc} {endN : Option Frame.Run.Node} (hs : SFunc.RunSpine c nd (.dest f) endN)
    (k : ∀ nx, Burn nd.start.state nx.start.state → nx.start.context = nd.start.context →
      SFunc.RunSpine c nx f endN → StoreKeysOk B okS okT nx) :
    StoreKeysOk B okS okT nd := by
  cases hs with
  | dest hop hpn hb hs' =>
    exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
      (k _ hb (parentNext_context hpn).1 hs')

theorem StoreKeysOk.of_branch {c : Cert} {B : U256} {okS okT : SVal → Bool}
    {nd : Frame.Run.Node} {f g : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine c nd (.branch f g) endN)
    (kz : ∀ nx d, PopBurn [d, 0] nd.start.state nx.start.state →
      nx.start.context = nd.start.context → SFunc.RunSpine c nx f endN → StoreKeysOk B okS okT nx)
    (knz : ∀ nx d w, w ≠ 0 → PopBurn [d, w] nd.start.state nx.start.state →
      nx.start.context = nd.start.context → SFunc.RunSpine c nx g endN → StoreKeysOk B okS okT nx) :
    StoreKeysOk B okS okT nd := by
  cases hs with
  | zero d hop hpn pb hs' =>
    exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
      (kz _ d pb (parentNext_context hpn).1 hs')
  | succ d w hw hop hpn pb hs' =>
    exact storeKeysOk_cons hop (by intro h; cases h) (by intro h; cases h) hpn
      (knz _ d w hw pb (parentNext_context hpn).1 hs')

end Blanc.Lift.Keys
