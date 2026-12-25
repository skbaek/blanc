import Blanc.Lift.SymRun

/-!
# Symbolic execution is sound

`walk_sound`: to evaluate a tree from a state, evaluate it from every place where the walk stops.
-/

namespace Blanc.Lift

open Jaune

section

variable {R : CallRule} {fs gs : List SFunc} {W : World} {ctx : CallContext} {a b : Core}
  {f g : SFunc} {k c c₀ i : Nat} {Q : End → Trace → Prop} {e : End} {H : Trace} {d : U256}
  {S : List U256}

namespace After

theorem lt (after : After R fs W ctx gs k Q e c H) : c < k := by
  unfold After at after
  split at after <;> exact after.1

/-- The budget may start before `c₀`. -/
theorem cost {gs : List SFunc} {k : Nat} {Q : End → Trace → Prop} {e : End} {H : Trace}
    (after : After R fs W ctx gs (k - c₀) Q e c H) : After R fs W ctx gs k Q e (c₀ + c) H := by
  unfold After at after ⊢
  split at after
  · obtain ⟨lt, rest⟩ := after
    rw [Nat.sub_sub] at rest
    exact ⟨by omega, rest⟩
  · obtain ⟨lt, q⟩ := after
    refine ⟨by omega, q⟩

/-- The trace may start with `H₀`. -/
theorem trace {H₀ : Trace} (after : After R fs W ctx gs k (fun e H => Q e (H₀ ++ H)) e c H) :
    After R fs W ctx gs k Q e c (H₀ ++ H) := by
  unfold After at after ⊢
  split at after
  · simp only [List.append_assoc]
    exact after
  · exact after

theorem halts (lt : c < k) (q : Q e H) (halts : e.Halts) : After R fs W ctx gs k Q e c H := by
  unfold After
  split
  · exact halts.elim
  · exact ⟨lt, q⟩

end After

namespace SFunc.Under

theorem mono {Q' : End → Trace → Prop} (ends : SFunc.Under R fs W ctx gs a f k Q)
    (more : ∀ e H, Q e H → Q' e H) : SFunc.Under R fs W ctx gs a f k Q' := by
  obtain ⟨e, c, H, ev, after⟩ := ends
  refine ⟨e, c, H, ev, ?_⟩
  clear ev
  induction gs generalizing k Q Q' e c H with
  | nil => exact ⟨after.1, more _ _ after.2⟩
  | cons g gs ih =>
    cases e with
    | returned b =>
      obtain ⟨lt, e', c', H', ev, after⟩ := after
      exact ⟨lt, e', c', H', ev, ih (fun e H => more e _) _ _ _ after⟩
    | finished | reverted | stuck => exact ⟨after.1, more _ _ after.2⟩

theorem next {n : NextOp} (quiet : Quiet W ctx a n c b)
    (rest : SFunc.Under R fs W ctx gs b f (k - c) Q) :
    SFunc.Under R fs W ctx gs a (.next n f) k Q := by
  obtain ⟨e, c', H, ev, after⟩ := rest
  exact ⟨e, _, H, .next quiet ev, after.cost⟩

theorem keccak {off size : U256} (stack : a.stack = off :: size :: S)
    (quiet : Quiet W ctx a (.plain .keccak256) c b)
    (rest : SFunc.Under R fs W ctx gs b f (k - c)
      fun e H => Q e (.hash (a.memory.read off.toNat size.toNat).1 :: H)) :
    SFunc.Under R fs W ctx gs a (.next (.plain .keccak256) f) k Q := by
  obtain ⟨e, c', H, ev, after⟩ := rest
  exact ⟨e, _, _, .keccak stack quiet ev, after.cost.trace (H₀ := [_])⟩

theorem dest (rest : SFunc.Under R fs W ctx gs a f (k - 1) Q) :
    SFunc.Under R fs W ctx gs a (.dest f) k Q := by
  obtain ⟨e, c', H, ev, after⟩ := rest
  exact ⟨e, _, H, .dest ev, after.cost⟩

theorem pcAt {p : Nat} (room : a.stack.length < 1024)
    (rest : SFunc.Under R fs W ctx gs { a with stack := p.toU256 :: a.stack } f (k - 2) Q) :
    SFunc.Under R fs W ctx gs a (.pcAt p f) k Q := by
  obtain ⟨e, c', H, ev, after⟩ := rest
  exact ⟨e, _, H, .pcAt room ev, after.cost⟩

theorem branch {w : U256} (stack : a.stack = d :: w :: S)
    (zero : w = 0 → SFunc.Under R fs W ctx gs { a with stack := S } f (k - 10) Q)
    (succ : w ≠ 0 → SFunc.Under R fs W ctx gs { a with stack := S } g (k - 10) Q) :
    SFunc.Under R fs W ctx gs a (.branch f g) k Q := by
  by_cases h : w = 0
  · obtain ⟨e, c', H, ev, after⟩ := zero h
    exact ⟨e, _, H, .zero (h ▸ stack) ev, after.cost⟩
  · obtain ⟨e, c', H, ev, after⟩ := succ h
    exact ⟨e, _, H, .succ h stack ev, after.cost⟩

theorem branchTo {w : U256} (stack : a.stack = d :: w :: S)
    (zero : w = 0 → SFunc.Under R fs W ctx gs { a with stack := S } f (k - 10) Q)
    (succ : w ≠ 0 → ∃ g, fs[i]? = some g ∧
      SFunc.Under R fs W ctx gs { a with stack := S } g (k - 10) Q) :
    SFunc.Under R fs W ctx gs a (.branchTo f i) k Q := by
  by_cases h : w = 0
  · obtain ⟨e, c', H, ev, after⟩ := zero h
    exact ⟨e, _, H, .toZero (h ▸ stack) ev, after.cost⟩
  · obtain ⟨g, look, e, c', H, ev, after⟩ := succ h
    exact ⟨e, _, H, .toSucc h look stack ev, after.cost⟩

theorem jump (stack : a.stack = d :: S) (rest : ∃ g, fs[i]? = some g ∧
      SFunc.Under R fs W ctx gs { a with stack := S } g (k - 8) Q) :
    SFunc.Under R fs W ctx gs a (.jump i) k Q := by
  obtain ⟨g, look, e, c', H, ev, after⟩ := rest
  exact ⟨e, _, H, .jump look stack ev, after.cost⟩

/-- A call, by going into the routine. -/
theorem callNext (stack : a.stack = d :: S) (look : fs[i]? = some g)
    (rest : SFunc.Under R fs W ctx (f :: gs) { a with stack := S } g (k - 8) Q) :
    SFunc.Under R fs W ctx gs a (.callNext i f) k Q := by
  obtain ⟨e, c, H, ev, after⟩ := rest
  have cost := after.lt
  cases e with
  | returned b =>
    obtain ⟨_, e', c', H', ev', after⟩ := after
    rw [Nat.sub_sub] at after
    exact ⟨e', _, _, .callRet look stack ev ev', after.cost.trace⟩
  | finished | reverted | stuck =>
    exact ⟨_, _, H, .callHalt look stack (by exact trivial) ev,
      .halts (by omega) after.2 (by exact trivial)⟩

theorem ret (stack : a.stack = d :: S)
    (rest : SFunc.Under R fs W ctx gs { a with stack := S } g (k - 8) Q) :
    SFunc.Under R fs W ctx (g :: gs) a .ret k Q := by
  obtain ⟨e, c, H, ev, after⟩ := rest
  have cost := after.lt
  exact ⟨_, _, _, .ret stack, by omega, e, c, H, ev, after⟩

theorem ret_last (stack : a.stack = d :: S) (lt : 8 < k)
    (q : Q (.returned { a with stack := S }) []) : SFunc.Under R fs W ctx [] a .ret k Q :=
  ⟨_, _, _, .ret stack, lt, q⟩

theorem revert (lt : 0 < k) (q : Q .stuck []) : SFunc.Under R fs W ctx gs a (.last .revert) k Q :=
  ⟨_, _, _, .revertStuck, .halts lt q (by exact trivial)⟩

theorem undefined (lt : 0 < k) (q : Q .stuck []) : SFunc.Under R fs W ctx gs a .undefined k Q :=
  ⟨_, _, _, .undefined, .halts lt q (by exact trivial)⟩

end SFunc.Under

end

namespace Sym

variable {F : Facts} {ρ : Env} {s t : St} {m : Memory}

/-! ## Memory sizes -/

private theorem ceil_le {n l : Nat} (le : n ≤ l) (words : 32 ∣ l) : 32 * ceilDiv n 32 ≤ l := by
  obtain ⟨q, rfl⟩ := words
  simp only [ceilDiv]
  split <;> omega

theorem size_access {n i k l : Nat} (now : n ≤ l) (more : i + k ≤ l) (words : 32 ∣ l) :
    memorySizeAfterAccess n i k ≤ l := by
  simp only [memorySizeAfterAccess]
  split
  · exact now
  · have h1 := ceil_le now words
    have h2 := ceil_le more words
    simp only [Nat.max_def]
    split <;> omega

theorem size_write {m : Memory} {i l : Nat} {bs : Bytes} (now : m.size ≤ l)
    (more : i + bs.length ≤ l) (words : 32 ∣ l) : (m.write i bs).size ≤ l := by
  cases bs with
  | nil => exact now
  | cons b bs =>
    simp only [Memory.write]
    split
    · split <;> exact now
    · change ceil32 (i + (b :: bs).length) ≤ l
      obtain ⟨q, rfl⟩ := words
      unfold ceil32
      split <;> omega

theorem size_le_access (n i k : Nat) : n ≤ memorySizeAfterAccess n i k := by
  simp only [memorySizeAfterAccess, ceilDiv, Nat.max_def]
  repeat' split
  all_goals omega

theorem size_le_write (m : Memory) (i : Nat) (bs : Bytes) : m.size ≤ (m.write i bs).size := by
  cases bs with
  | nil => exact Nat.le_refl _
  | cons b bs =>
    simp only [Memory.write]
    split
    · split <;> exact Nat.le_refl _
    · change m.size ≤ ceil32 (i + (b :: bs).length)
      unfold ceil32
      split <;> omega

theorem write_inside (m : Memory) (i : Nat) (bs : Bytes) :
    bs.length = 0 ∨ i + bs.length ≤ (m.write i bs).size := by
  cases bs with
  | nil => exact .inl rfl
  | cons b bs =>
    right
    simp only [Memory.write]
    split
    · split <;> assumption
    · change _ ≤ ceil32 (i + (b :: bs).length)
      unfold ceil32
      split <;> omega

/-! ## Addresses -/

/-- A capped address does not wrap around. -/
theorem address (hold : F.Hold ρ) {x : Exp} {n : Nat} (cap : F.capped depth x.base (x.off + n) = true) :
    (x.den ρ).toNat = (x.base.den ρ).toNat + x.off ∧
      (x.base.den ρ).toNat + x.off + n ≤ ρ.limit := by
  have le := Facts.capped_sound hold cap
  have small := hold.small
  refine ⟨?_, by omega⟩
  rw [Exp.den_base ρ x, U256.toNat_add_toU256_of_lt (by omega)]

theorem Shows.read (shows : Shows ρ s.writes m) (i n : Nat) :
    (m.read i n).1 = range ρ s.writes i n := by
  rw [Memory.read_eq_map]
  apply List.map_congr_left
  intro k _
  exact shows.bytes _

theorem Shows.extend {ws : List Wr} (shows : Shows ρ ws m) (hold : F.Hold ρ) {i n : Nat}
    (inside : i + n ≤ ρ.limit) : Shows ρ ws (m.extend i n) :=
  ⟨shows.bytes, size_access shows.size inside hold.words,
    Nat.le_trans shows.grown (size_le_access ..),
    fun w h => (shows.holds w h).imp_right fun le => Nat.le_trans le (size_le_access ..)⟩

theorem string_sound (hold : F.Hold ρ) (ok : ∀ w ∈ s.writes, w.ok = true)
    (shows : Shows ρ s.writes m) {x str : Exp} {n : Nat} (h : s.string F x n = some str) :
    str.str ρ = (m.read (x.den ρ).toNat n).1 ∧ (x.den ρ).toNat + n ≤ ρ.limit := by
  rw [St.string] at h
  cases cap : F.capped depth x.base (x.off + n) with
  | false => rw [cap] at h; cases h
  | true =>
    rw [cap, Bool.cond_true] at h
    obtain ⟨at_, inside⟩ := address hold cap
    rw [at_, shows.read]
    exact ⟨fetch_sound hold ok h, inside⟩

/-! ## One instruction -/

private theorem limb (a b : UInt64) :
    ((a <<< 8) ||| (b >>> 56)).toNat = 256 * (a.toNat % 2 ^ 56) + b.toNat / 2 ^ 56 := by
  have hb := UInt64.toNat_lt b
  have low : (a <<< 8).toNat = (a.toNat % 2 ^ 56) <<< 8 := by
    rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    change a.toNat * 2 ^ 8 % 2 ^ 64 = _
    omega
  have high : (b >>> 56).toNat = b.toNat / 2 ^ 56 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  rw [UInt64.toNat_or, low, high, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  omega

private theorem last (a : UInt64) (b : UInt8) :
    ((a <<< 8) ||| b.toUInt64).toNat = 256 * (a.toNat % 2 ^ 56) + b.toNat := by
  have hb := UInt8.toNat_lt b
  have low : (a <<< 8).toNat = (a.toNat % 2 ^ 56) <<< 8 := by
    rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    change a.toNat * 2 ^ 8 % 2 ^ 64 = _
    omega
  rw [UInt64.toNat_or, low, UInt8.toNat_toUInt64, ← Nat.shiftLeft_add_eq_or_of_lt (by omega),
    Nat.shiftLeft_eq]
  omega

private theorem limbs (a b c d : UInt64) : U256.toNat ((a, b), (c, d)) =
    a.toNat * 2 ^ 192 + b.toNat * 2 ^ 128 + c.toNat * 2 ^ 64 + d.toNat := by
  have hb := UInt64.toNat_lt b
  have hc := UInt64.toNat_lt c
  have hd := UInt64.toNat_lt d
  change (((a.toNat <<< 64) ||| b.toNat) <<< 128) ||| ((c.toNat <<< 64) ||| d.toNat) = _
  rw [← Nat.shiftLeft_add_eq_or_of_lt hb, ← Nat.shiftLeft_add_eq_or_of_lt hd,
    ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
  simp only [Nat.shiftLeft_eq]
  omega

private theorem shifted {a b c d n x : Nat}
    (value : a * 2 ^ 192 + b * 2 ^ 128 + c * 2 ^ 64 + d = n % 2 ^ 256) (hb : b < 2 ^ 64)
    (hc : c < 2 ^ 64) (hd : d < 2 ^ 64) (hx : x < 2 ^ 8) :
    (256 * (a % 2 ^ 56) + b / 2 ^ 56) * 2 ^ 192 + (256 * (b % 2 ^ 56) + c / 2 ^ 56) * 2 ^ 128 +
      (256 * (c % 2 ^ 56) + d / 2 ^ 56) * 2 ^ 64 + (256 * (d % 2 ^ 56) + x) =
      (256 * n + x) % 2 ^ 256 := by
  have low : (256 * n + x) % 2 ^ 256 = 256 * (n % 2 ^ 248) + x := by omega
  have cut : n % 2 ^ 248 = (a % 2 ^ 56) * 2 ^ 192 + b * 2 ^ 128 + c * 2 ^ 64 + d := by
    have : n % 2 ^ 248 = n % 2 ^ 256 % 2 ^ 248 := by omega
    rw [this, ← value]
    omega
  rw [low, cut]
  have eb := Nat.div_add_mod b (2 ^ 56)
  have ec := Nat.div_add_mod c (2 ^ 56)
  have ed := Nat.div_add_mod d (2 ^ 56)
  generalize a % 2 ^ 56 = a', b / 2 ^ 56 = b1, b % 2 ^ 56 = b0, c / 2 ^ 56 = c1, c % 2 ^ 56 = c0,
    d / 2 ^ 56 = d1, d % 2 ^ 56 = d0 at *
  rw [← eb, ← ec, ← ed]
  grind

private theorem natOf_go : ∀ (bs : Bytes) (n : Nat) (l3 l2 l1 l0 : UInt64),
    (⟨⟨l3, l2⟩, ⟨l1, l0⟩⟩ : U256) = n.toU256 →
      Bytes.toU256.go l3 l2 l1 l0 bs = (natOf bs n).toU256
  | [], _, _, _, _, _, h => h
  | b :: bs, n, l3, l2, l1, l0, h => by
    rw [Bytes.toU256.go, natOf]
    refine natOf_go bs _ _ _ _ _ (U256.toNat_inj _ _ ?_)
    have value : l3.toNat * 2 ^ 192 + l2.toNat * 2 ^ 128 + l1.toNat * 2 ^ 64 + l0.toNat =
        n % 2 ^ 256 := by
      rw [← limbs, ← Nat.lowBits_eq, ← U256.toNat_toU256]
      exact congrArg U256.toNat h
    rw [U256.toNat_toU256, Nat.lowBits_eq, limbs, limb, limb, limb, last]
    exact shifted value (UInt64.toNat_lt l2) (UInt64.toNat_lt l1) (UInt64.toNat_lt l0)
      (UInt8.toNat_lt b)

theorem natOf_eq (bs : Bytes) : (natOf bs 0).toU256 = bs.toU256 :=
  (natOf_go bs 0 0 0 0 0 rfl).symm

private theorem swap_map (ρ : Env) {S T : List Exp} {i : Nat}
    (h : Jaune.List.swap S i = some T) :
    Jaune.List.swap (S.map (Exp.den ρ) ++ ρ.tail) i = some (T.map (Exp.den ρ) ++ ρ.tail) := by
  cases S with
  | nil => cases h
  | cons x S =>
    simp only [Jaune.List.swap, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨y, at_, rfl⟩ := h
    have lt : i < S.length := (List.getElem?_eq_some_iff.mp at_).1
    simp only [Jaune.List.swap, List.map_cons, List.cons_append, Option.bind_eq_bind]
    rw [List.getElem?_append_left (by rw [List.length_map]; exact lt), List.getElem?_map, at_,
      Option.map_some, Option.bind_some, List.set_append_left _ _ (by rw [List.length_map]; exact lt),
      List.map_set]

/-- What a step means: an instruction that neither calls nor reads the gas, with what it hashes. -/
structure Steps (ρ : Env) (W : World) (n : NextOp) (s t : St) (m : Memory) : Prop where
  run : ∃ m' c, Shows ρ t.writes m' ∧ t.cost = s.cost + c ∧
    Quiet W ρ.ctx (s.core ρ m) n c (t.core ρ m') ∧
    ((t.hashed = s.hashed) ∨ ∃ off size S str, n = .plain .keccak256 ∧
      (s.core ρ m).stack = off :: size :: S ∧ t.hashed = s.hashed ++ [str] ∧
      str.str ρ = (m.read off.toNat size.toNat).1)
  ok : ∀ w ∈ t.writes, w.ok = true

private theorem length_core (ρ : Env) (S : List Exp) :
    (S.map (Exp.den ρ) ++ ρ.tail).length = S.length + ρ.tail.length := by
  rw [List.length_append, List.length_map]

theorem put_room (hold : F.Hold ρ) {x : Exp} {S : List Exp} {c : Nat} (h : s.put F x S c = some t) :
    (S.map (Exp.den ρ) ++ ρ.tail).length < 1024 ∧
      t = { s with stack := x :: S, cost := s.cost + c } := by
  rw [St.put] at h
  cases lt : Nat.blt S.length F.room with
  | false => rw [lt] at h; cases h
  | true =>
    rw [lt, Bool.cond_true, Option.some.injEq] at h
    rw [Nat.blt_eq] at lt
    have := hold.room
    exact ⟨by rw [length_core]; omega, h.symm⟩

/-- An instruction that pushes `x` and leaves memory alone. -/
private theorem put_steps (hold : F.Hold ρ) (ok : ∀ w ∈ s.writes, w.ok = true)
    (shows : Shows ρ s.writes m) {W : World} {n : NextOp} {x : Exp} {S : List Exp} {c : Nat}
    (h : s.put F x S c = some t)
    (quiet : (S.map (Exp.den ρ) ++ ρ.tail).length < 1024 → Quiet W ρ.ctx (s.core ρ m) n c
      ⟨x.den ρ :: (S.map (Exp.den ρ) ++ ρ.tail), m, ρ.returnData⟩) : Steps ρ W n s t m := by
  obtain ⟨room, rfl⟩ := put_room hold h
  exact ⟨⟨m, c, shows, rfl, quiet room, .inl rfl⟩, ok⟩

private theorem binOf_quiet {op : PlainOp} {o : Bin} {c : Nat} (h : binOf op = some (o, c))
    {W : World} {ctx : CallContext} {a : Core} {x y : U256} {S : List U256}
    (stack : a.stack = x :: y :: S) (room : S.length < 1024) :
    Quiet W ctx a (.plain op) c { a with stack := o.den x y :: S } := by
  cases op <;> simp only [binOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> exact Quiet.binary (av := fun _ => true) rfl rfl stack room

private theorem shiftOf_quiet {op : PlainOp} {o : Bin} (h : shiftOf op = some o)
    {W : World} {ctx : CallContext} (on : ctx.block.rules.opcodes.shifts = true) {a : Core}
    {x y : U256} {S : List U256} (stack : a.stack = x :: y :: S) (room : S.length < 1024) :
    Quiet W ctx a (.plain op) 3 { a with stack := o.den x y :: S } := by
  cases op <;> simp only [shiftOf, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    exact Quiet.binary (av := OpcodeRules.shifts) rfl on stack room

private theorem readOf_quiet {op : PlainOp} {x : Exp} (h : readOf op = some x) {W : World}
    {S : List U256} (room : S.length < 1024) :
    Quiet W ρ.ctx ⟨S, m, ρ.returnData⟩ (.plain op) 2 ⟨x.den ρ :: S, m, ρ.returnData⟩ := by
  cases op <;> simp only [readOf, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact Quiet.address room
  · exact Quiet.callvalue room
  · exact Quiet.calldatasize room
  · exact Quiet.returndatasize room

theorem stepPlain_sound (hold : F.Hold ρ) (ok : ∀ w ∈ s.writes, w.ok = true)
    (shows : Shows ρ s.writes m) (W : World) {op : PlainOp} (h : stepPlain F op s = some t) :
    Steps ρ W (.plain op) s t m := by
  rw [stepPlain] at h
  split at h
  · rename_i o c is
    split at h
    · rename_i x y S stack
      refine put_steps hold ok shows h fun room => ?_
      rw [Exp.den_op]
      exact binOf_quiet is (by rw [St.core, stack]; rfl) room
    · cases h
  · split at h
    · rename_i o is
      split at h
      · rename_i x y S stack
        cases on : F.shifts with
        | false => rw [on] at h; cases h
        | true =>
          rw [on, Bool.cond_true] at h
          refine put_steps hold ok shows h fun room => ?_
          rw [Exp.den_op]
          exact shiftOf_quiet is (hold.shifts on) (by rw [St.core, stack]; rfl) room
      · cases h
    · split at h
      · rename_i x is
        exact put_steps hold ok shows h fun room => readOf_quiet is room
      · cases h

theorem store_sound (hold : F.Hold ρ) (ok : ∀ w ∈ s.writes, w.ok = true)
    (shows : Shows ρ s.writes m) {m₀ : Memory} (same : ∀ j, m₀.byteAt j = m.byteAt j)
    (size : m₀.size ≤ ρ.limit) (more : m.size ≤ m₀.size) {W : World} {op : PlainOp} {x str : Exp}
    {l c : Nat} {S : List Exp} (len : str.size = some l) (h : s.store F x l str S c = some t)
    (quiet : Quiet W ρ.ctx (s.core ρ m) (.plain op) c
      ⟨S.map (Exp.den ρ) ++ ρ.tail, m₀.write (x.den ρ).toNat (str.str ρ), ρ.returnData⟩) :
    Steps ρ W (.plain op) s t m := by
  rw [St.store] at h
  cases cap : F.capped depth x.base (x.off + l) with
  | false => rw [cap] at h; cases h
  | true =>
    rw [cap, Bool.cond_true, Option.some.injEq] at h
    subst h
    obtain ⟨at_, inside⟩ := address hold cap
    have long := Exp.length_str ρ len
    refine ⟨⟨m₀.write (x.den ρ).toNat (str.str ρ), c, ⟨?_, ?_, ?_, ?_⟩, rfl, quiet, .inl rfl⟩, ?_⟩
    · intro j
      rw [Memory.byteAt_write, overlay, at_, long, same, shows.bytes]
    · exact size_write size (by rw [at_, long]; exact inside) hold.words
    · exact Nat.le_trans shows.grown (Nat.le_trans more (size_le_write ..))
    · intro w member
      rcases List.mem_cons.mp member with rfl | member
      · have := write_inside m₀ (x.den ρ).toNat (str.str ρ)
        rw [long, at_] at this
        rwa [at_]
      · exact (shows.holds w member).imp_right fun le =>
          Nat.le_trans le (Nat.le_trans more (size_le_write ..))
    · intro w member
      rcases List.mem_cons.mp member with rfl | member
      · rw [Wr.ok, len]
        exact Nat.beq_refl l
      · exact ok w member

private theorem copy_store {x str : Exp} {n : Nat} {S : List Exp} (h : s.copy F x n str S = some t) :
    str.size = some n ∧ s.store F x n str S (3 + 3 * ceilDiv n 32) = some t := by
  rw [St.copy] at h
  split at h
  · rename_i l len
    cases same : Nat.beq l n with
    | false => rw [same] at h; cases h
    | true =>
      rw [same] at h
      rw [Nat.beq_eq] at same
      exact ⟨same ▸ len, h⟩
  · cases h

private theorem low_byte (x : U256) : (x.toBytes.drop 31).take 1 = [x.2.2.toUInt8] := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  change [d.toUInt32.toUInt16.toUInt8] = _
  rw [UInt64.toUInt16_toUInt32, UInt64.toUInt8_toUInt16]

theorem step_sound (hold : F.Hold ρ) (ok : ∀ w ∈ s.writes, w.ok = true)
    (shows : Shows ρ s.writes m) (W : World) {n : NextOp} (h : step F n s = some t) :
    Steps ρ W n s t m := by
  unfold step at h
  split at h
  · cases on : F.push0 with
    | false => rw [on] at h; cases h
    | true =>
      rw [on, Bool.cond_true] at h
      exact put_steps hold ok shows h fun room => Quiet.push0 (hold.push0 on) room
  · refine put_steps hold ok shows h fun room => ?_
    rw [Exp.den, natOf_eq]
    exact Quiet.push (List.cons_ne_nil _ _) room
  · split at h
    · rename_i S stack
      cases lt : Nat.blt S.length F.room with
      | false => rw [lt] at h; cases h
      | true =>
        rw [lt, Bool.cond_true, Option.some.injEq] at h
        rw [Nat.blt_eq] at lt
        subst h
        have := hold.room
        exact ⟨⟨m, 2, shows, rfl, Quiet.pop (by rw [St.core, stack]; rfl)
          (by rw [length_core]; change S.length + _ < 1024; omega), .inl rfl⟩, ok⟩
    · cases h
  · split at h
    · rename_i x at_
      refine put_steps hold ok shows h fun room => Quiet.dup ?_ room
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      change (s.stack.map (Exp.den ρ) ++ ρ.tail)[_]? = _
      rw [List.getElem?_append_left (by rw [List.length_map]; exact lt), List.getElem?_map, at_]
      rfl
    · cases h
  · split at h
    · rename_i S swapped
      cases h
      exact ⟨⟨m, 3, shows, rfl, Quiet.swap (swap_map ρ swapped), .inl rfl⟩, ok⟩
    · cases h
  · split at h
    · rename_i x S stack
      refine put_steps hold ok shows h fun room => ?_
      rw [Exp.den_isz]
      exact Quiet.unary (av := fun _ => true) (f := (U256.eqCheck · 0)) rfl rfl
        (by rw [St.core, stack]; rfl) room
    · cases h
  · split at h
    · rename_i x S stack
      refine put_steps hold ok shows h fun room => ?_
      rw [Exp.den_inv]
      exact Quiet.unary (av := fun _ => true) (f := (~~~ ·)) rfl rfl
        (by rw [St.core, stack]; rfl) room
    · cases h
  · split at h
    · rename_i x S stack
      split at h
      · rename_i v read
        obtain ⟨same, inside⟩ := string_sound hold ok shows read
        obtain ⟨room, rfl⟩ := put_room hold h
        refine ⟨⟨m.extend (x.den ρ).toNat 32, 3, shows.extend hold inside, rfl, ?_, .inl rfl⟩, ok⟩
        have quiet := Quiet.mload (W := W) (ctx := ρ.ctx) (a := s.core ρ m) (i := x.den ρ)
          (by rw [St.core, stack]; rfl) room
        have den : v.joinS.den ρ = Bytes.toU256 (m.read (x.den ρ).toNat 32).1 := by
          rw [Exp.den_joinS, same]
        simp only [St.core, List.map_cons, den]
        exact quiet
      · cases h
    · cases h
  · split at h
    · rename_i x v S stack
      refine store_sound hold ok shows (fun _ => rfl) shows.size (Nat.le_refl _) rfl h ?_
      have word : ((Exp.seg v 0 32 .nil).str ρ) = (v.den ρ).toBytes := by
        rw [Exp.str_seg, Exp.str_nil, List.append_nil, List.drop_zero,
          List.take_of_length_le (Nat.le_refl 32)]
      rw [word]
      exact Quiet.mstore (by rw [St.core, stack]; rfl)
    · cases h
  · split at h
    · rename_i x v S stack
      refine store_sound hold ok shows (fun _ => rfl) shows.size (Nat.le_refl _) rfl h ?_
      rw [Exp.str_seg, Exp.str_nil, List.append_nil, low_byte]
      exact Quiet.mstore8 (by rw [St.core, stack]; rfl)
    · cases h
  · split at h
    · rename_i x y n S stack
      obtain ⟨len, h⟩ := copy_store h
      refine store_sound hold ok shows (fun _ => rfl) shows.size (Nat.le_refl _) len h ?_
      have size : n % wordSize = (n.toU256).toNat := by
        rw [U256.toNat_toU256, Nat.lowBits_eq]; rfl
      rw [Exp.str_data, Exp.str_nil, List.append_nil, size]
      exact Quiet.calldatacopy (by rw [St.core, stack]; rfl)
    · cases h
  · split at h
    · rename_i x y n S stack
      cases on : F.mcopy with
      | false => rw [on] at h; cases h
      | true =>
        rw [on, Bool.cond_true] at h
        split at h
        · rename_i str read
          obtain ⟨len, h⟩ := copy_store h
          obtain ⟨same, inside⟩ := string_sound hold ok shows read
          refine store_sound hold ok shows (m₀ := m.extend (y.den ρ).toNat (n % wordSize))
            (fun _ => rfl) (shows.extend hold inside).size (size_le_access ..) len h ?_
          have size : n % wordSize = (n.toU256).toNat := by
            rw [U256.toNat_toU256, Nat.lowBits_eq]; rfl
          rw [same, size]
          exact Quiet.mcopy (hold.mcopy on) (by rw [St.core, stack]; rfl)
        · cases h
    · cases h
  · split at h
    · rename_i x S stack
      cases on : F.clz with
      | false => rw [on] at h; cases h
      | true =>
        rw [on, Bool.cond_true] at h
        exact put_steps hold ok shows h fun room =>
          Quiet.clz (hold.clz on) (by rw [St.core, stack]; rfl) room
    · cases h
  · split at h
    · rename_i x n S stack
      rw [St.hash] at h
      split at h
      · rename_i str read
        obtain ⟨same, inside⟩ := string_sound hold ok shows read
        obtain ⟨room, rfl⟩ := put_room hold h
        have len : n % wordSize = (n.toU256).toNat := by
          rw [U256.toNat_toU256, Nat.lowBits_eq]; rfl
        rw [len] at same inside ⊢
        refine ⟨⟨m.extend (x.den ρ).toNat n.toU256.toNat, _, shows.extend hold inside, rfl, ?_,
          .inr ⟨x.den ρ, n.toU256, _, str, rfl, by rw [St.core, stack]; rfl, rfl, same⟩⟩, ok⟩
        have quiet := Quiet.keccak256 (W := W) (ctx := ρ.ctx) (a := s.core ρ m) (off := x.den ρ)
          (size := n.toU256) (by rw [St.core, stack]; rfl) room
        have den : (Exp.keccak str).den ρ = (m.read (x.den ρ).toNat n.toU256.toNat).1.keccak := by
          rw [Exp.den, same]
        simp only [St.core, List.map_cons, den]
        exact quiet
      · cases h
    · cases h
  · split at h
    · rename_i x S stack
      exact put_steps hold ok shows h fun room =>
        Quiet.calldataload (by rw [St.core, stack]; rfl) room
    · cases h
  · exact stepPlain_sound hold ok shows W h
  · cases h

/-! ## The walk -/

private theorem traceOf_append (ρ : Env) (hs : List Exp) (x : Exp) :
    traceOf ρ (hs ++ [x]) = traceOf ρ hs ++ [.hash (x.str ρ)] := by
  induction hs with
  | nil => rfl
  | cons h hs ih => rw [List.cons_append, traceOf, traceOf, ih, List.cons_append]

theorem Entries.find_mem {es : Entries} {i : Nat} {g : SFunc} (h : es.find i = some g) :
    (i, g) ∈ es := by
  induction es with
  | nil => cases h
  | cons p es ih =>
    obtain ⟨j, g'⟩ := p
    rw [Entries.find] at h
    cases same : Nat.beq j i with
    | true =>
      rw [same, Bool.cond_true, Option.some.injEq] at h
      rw [Nat.beq_eq] at same
      subst h same
      exact List.mem_cons_self
    | false =>
      rw [same, Bool.cond_false] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- What a walk claims: the code ends as `Q` wants if it does from every place the walk stopped
at. -/
def Sound (R : CallRule) (fs : List SFunc) (W : World) (ρ : Env) (k : Nat) (Q : End → Trace → Prop)
    (walk : List SFunc → SFunc → St → Out) : Prop :=
  ∀ gs f {s : St} {m : Memory}, (∀ w ∈ s.writes, w.ok = true) → Shows ρ s.writes m →
    (walk gs f s).Goals R fs W ρ k Q →
      SFunc.Under R fs W ρ.ctx gs (s.core ρ m) f (k - s.cost) fun e H => Q e (traceOf ρ s.hashed ++ H)

theorem walkIn_sound (hold : F.Hold ρ) {R : CallRule} {fs : List SFunc} {W : World} {k : Nat}
    {Q : End → Trace → Prop} {es : Entries} (look : ∀ p ∈ es, fs[p.1]? = some p.2)
    {enter : List SFunc → SFunc → St → Out} (inner : Sound R fs W ρ k Q enter) :
    Sound R fs W ρ k Q (walkIn F es enter) := by
  have fork : ∀ {c : Exp} {x y : Out}, (branchOn c x y).Goals R fs W ρ k Q →
      (c.den ρ = 0 → x.Goals R fs W ρ k Q) ∧ (c.den ρ ≠ 0 → y.Goals R fs W ρ k Q) := by
    intro c x y goals
    rw [branchOn] at goals
    split at goals
    · rename_i known
      refine ⟨fun _ => goals, fun no => (no ?_).elim⟩
      exact (Exp.known_sound ρ known).mp rfl
    · rename_i known
      exact ⟨fun zero => (Bool.false_ne_true ((Exp.known_sound ρ known).mpr zero)).elim,
        fun _ => goals⟩
    · exact ⟨fun h => goals.1 ((c.cond ρ).2.mpr h), fun h => goals.2 ((c.cond ρ).1.mpr h)⟩
  have into : ∀ {gs : List SFunc} {s : St} {m : Memory} {i : Nat},
      (∀ w ∈ s.writes, w.ok = true) → Shows ρ s.writes m →
      (goInto es enter gs s i).Goals R fs W ρ k Q → ∃ g, fs[i]? = some g ∧
        SFunc.Under R fs W ρ.ctx gs (s.core ρ m) g (k - s.cost)
          fun e H => Q e (traceOf ρ s.hashed ++ H) := by
    intro gs s m i ok shows goals
    rw [goInto] at goals
    split at goals
    · rename_i g found
      exact ⟨g, look _ (Entries.find_mem found), inner gs g ok shows goals⟩
    · exact goals m shows
  intro gs f
  induction f with
  | next n f ih =>
    intro s m ok shows goals
    rw [walkIn] at goals
    split at goals
    · rename_i t is
      obtain ⟨⟨m', c, shows', cost, quiet, hashed⟩, ok'⟩ := step_sound hold ok shows W is
      have rest := ih ok' shows' goals
      rw [cost, ← Nat.sub_sub] at rest
      rcases hashed with same | ⟨off, size, S, str, rfl, stack, more, bytes⟩
      · rw [same] at rest
        exact .next quiet rest
      · refine .keccak stack quiet (rest.mono fun e H q => ?_)
        rw [more, traceOf_append, List.append_assoc, bytes] at q
        exact q
    · exact goals m shows
  | dest f ih =>
    intro s m ok shows goals
    rw [walkIn] at goals
    cases stop : (F.block && Nat.blt 0 s.cost) with
    | true => rw [stop] at goals; exact goals m shows
    | false =>
    rw [stop] at goals
    refine .dest ?_
    rw [Nat.sub_sub]
    exact ih (s := { s with cost := s.cost + 1 }) ok shows goals
  | branch f g ihf ihg =>
    intro s m ok shows goals
    rw [walkIn] at goals
    split at goals
    · rename_i d c S stack
      obtain ⟨zero, succ⟩ := fork goals
      refine .branch (d := d.den ρ) (w := c.den ρ) (S := S.map (Exp.den ρ) ++ ρ.tail)
        (by rw [St.core, stack]; rfl) (fun h => ?_) (fun h => ?_) <;> rw [Nat.sub_sub]
      · exact ihf (s := { s with stack := S, cost := s.cost + 10 }) ok shows (zero h)
      · exact ihg (s := { s with stack := S, cost := s.cost + 10 }) ok shows (succ h)
    · exact goals m shows
  | branchTo f i ihf =>
    intro s m ok shows goals
    rw [walkIn] at goals
    split at goals
    · rename_i d c S stack
      obtain ⟨zero, succ⟩ := fork goals
      refine .branchTo (d := d.den ρ) (w := c.den ρ) (S := S.map (Exp.den ρ) ++ ρ.tail)
        (by rw [St.core, stack]; rfl) (fun h => ?_) (fun h => ?_) <;> rw [Nat.sub_sub]
      · exact ihf (s := { s with stack := S, cost := s.cost + 10 }) ok shows (zero h)
      · exact into (s := { s with stack := S, cost := s.cost + 10 }) ok shows (succ h)
    · exact goals m shows
  | jump i =>
    intro s m ok shows goals
    rw [walkIn] at goals
    split at goals
    · rename_i d S stack
      refine .jump (d := d.den ρ) (S := S.map (Exp.den ρ) ++ ρ.tail)
        (by rw [St.core, stack]; rfl) ?_
      rw [Nat.sub_sub]
      exact into (s := { s with stack := S, cost := s.cost + 8 }) ok shows goals
    · exact goals m shows
  | callNext i f =>
    intro s m ok shows goals
    rw [walkIn] at goals
    split at goals
    · rename_i d S g stack found
      refine .callNext (d := d.den ρ) (S := S.map (Exp.den ρ) ++ ρ.tail)
        (by rw [St.core, stack]; rfl) (look _ (Entries.find_mem found)) ?_
      rw [Nat.sub_sub]
      exact inner _ _ (s := { s with stack := S, cost := s.cost + 8 }) ok shows goals
    · exact goals m shows
  | ret =>
    intro s m ok shows goals
    unfold walkIn at goals
    split at goals
    · rename_i d S stack
      obtain ⟨lt, q⟩ := goals m shows
      refine .ret_last (d := d.den ρ) (S := S.map (Exp.den ρ) ++ ρ.tail)
        (by rw [St.core, stack]; rfl) (by change s.cost + 8 < k at lt; omega) ?_
      rw [List.append_nil]
      exact q
    · rename_i d S g gs stack
      refine .ret (d := d.den ρ) (S := S.map (Exp.den ρ) ++ ρ.tail)
        (by rw [St.core, stack]; rfl) ?_
      rw [Nat.sub_sub]
      exact inner _ _ (s := { s with stack := S, cost := s.cost + 8 }) ok shows goals
    · exact goals m shows
  | undefined =>
    intro s m ok shows goals
    exact .undefined (by have := goals.1; omega) (by rw [List.append_nil]; exact goals.2)
  | last l =>
    intro s m ok shows goals
    cases l with
    | revert => exact .revert (by have := goals.1; omega) (by rw [List.append_nil]; exact goals.2)
    | _ => exact goals m shows
  | pcAt p f ih =>
    intro s m ok shows goals
    rw [walkIn] at goals
    split at goals
    · rename_i t is
      obtain ⟨room, rfl⟩ := put_room hold is
      refine .pcAt room ?_
      rw [Nat.sub_sub]
      exact ih (s := { s with stack := .lit p :: s.stack, cost := s.cost + 2 }) ok shows goals
    · exact goals m shows

/-- **The walk is sound.** -/
theorem walk_sound (hold : F.Hold ρ) {R : CallRule} {fs : List SFunc} {W : World} {k : Nat}
    {Q : End → Trace → Prop} {es : Entries} (look : ∀ p ∈ es, fs[p.1]? = some p.2) :
    ∀ n, Sound R fs W ρ k Q (walk F es n)
  | 0 => walkIn_sound hold look fun _ _ _ m _ shows goals => goals m shows
  | n + 1 => walkIn_sound hold look (walk_sound hold look n)

end Sym

end Blanc.Lift
