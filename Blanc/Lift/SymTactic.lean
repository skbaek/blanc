import Lean.Elab.Deriving.ToExpr
import Blanc.Lift.SymSound

/-!
# `sym_run`

`sym_run` moves an evaluation goal `SFunc.Ends R fs W ctx ⟨S, m, rd⟩ f k Q` over straight code and
branches. It reads what it may use off the local context:

* `m.size ≤ L`, with `32 ∣ L` and `L < 2 ^ 256`: the bound on the memory (needed);
* `x.toNat + c ≤ y.toNat` and `x.toNat + c ≤ L`: where heap objects lie;
* `m.wordAt (x.toNat + c) = v` and `m.wordAt c = v`: words that are known;
* `T.length + r ≤ 1024`: the room above the unnamed rest `T` of the stack.

It goes into every routine without loops; `sym_run -[i, j]` does not go into the entries `i` and `j`.
`sym_block` stops at the next jump destination, such as the head of a loop.

It leaves one goal for each place where the walk stops and `omega` finds no contradiction, with the
new memory `m'`, its size, every word known of it (`at_x_c : m'.wordAt (x.toNat + c) = v`, `c` in
base 16), the strings written that are no such words (`text : (m'.read (x.toNat + c) n).1 = s`) and
its frame: outside the ranges written, `m'` is `m`. A goal after a branch has the condition as a
hypothesis.
-/

namespace Blanc.Lift.Sym

open Jaune

variable {F : Facts} {ρ : Env} {m : Memory}

/-! ## The premises, one at a time -/

theorem order_nil : ∀ t ∈ ([] : List (Exp × Nat × Exp)),
    (t.1.den ρ).toNat + t.2.1 ≤ (t.2.2.den ρ).toNat := fun _ h => (List.not_mem_nil h).elim

theorem order_cons {x y : Exp} {c : Nat} {ts : List (Exp × Nat × Exp)}
    (h : (x.den ρ).toNat + c ≤ (y.den ρ).toNat)
    (hs : ∀ t ∈ ts, (t.1.den ρ).toNat + t.2.1 ≤ (t.2.2.den ρ).toNat) :
    ∀ t ∈ (x, c, y) :: ts, (t.1.den ρ).toNat + t.2.1 ≤ (t.2.2.den ρ).toNat :=
  List.forall_mem_cons.mpr ⟨h, hs⟩

theorem order_const {y : Exp} {c : Nat} (h : c ≤ (y.den ρ).toNat) :
    ((Exp.lit 0).den ρ).toNat + c ≤ (y.den ρ).toNat := by
  have : ((Exp.lit 0).den ρ).toNat = 0 := by rw [Exp.den]; rfl
  omega

theorem caps_nil : ∀ t ∈ ([] : List (Exp × Nat)), (t.1.den ρ).toNat + t.2 ≤ ρ.limit :=
  fun _ h => (List.not_mem_nil h).elim

theorem caps_cons {x : Exp} {c : Nat} {ts : List (Exp × Nat)} (h : (x.den ρ).toNat + c ≤ ρ.limit)
    (hs : ∀ t ∈ ts, (t.1.den ρ).toNat + t.2 ≤ ρ.limit) :
    ∀ t ∈ (x, c) :: ts, (t.1.den ρ).toNat + t.2 ≤ ρ.limit :=
  List.forall_mem_cons.mpr ⟨h, hs⟩

theorem caps_const {c : Nat} (h : c ≤ ρ.limit) : ((Exp.lit 0).den ρ).toNat + c ≤ ρ.limit := by
  have : ((Exp.lit 0).den ρ).toNat = 0 := by rw [Exp.den]; rfl
  omega

theorem cells_nil : ∀ t ∈ ([] : List (Exp × Nat × Exp)),
    ρ.memory.wordAt ((t.1.den ρ).toNat + t.2.1) = t.2.2.den ρ := fun _ h => (List.not_mem_nil h).elim

theorem cells_cons {x v : Exp} {k : Nat} {ts : List (Exp × Nat × Exp)}
    (h : ρ.memory.wordAt ((x.den ρ).toNat + k) = v.den ρ)
    (hs : ∀ t ∈ ts, ρ.memory.wordAt ((t.1.den ρ).toNat + t.2.1) = t.2.2.den ρ) :
    ∀ t ∈ (x, k, v) :: ts, ρ.memory.wordAt ((t.1.den ρ).toNat + t.2.1) = t.2.2.den ρ :=
  List.forall_mem_cons.mpr ⟨h, hs⟩

theorem shows_nil (size : ρ.memory.size ≤ ρ.limit) : Shows ρ [] ρ.memory :=
  ⟨fun _ => rfl, size, Nat.le_refl _, fun _ h => (List.not_mem_nil h).elim⟩

/-! ## What is known at the end -/

/-- The word at `x + k`, when it can be read. -/
def peek (F : Facts) (ws : List Wr) (x : Exp) (k : Nat) : Option Exp :=
  (fetch F ws x k 32).map Exp.joinS

theorem Shows.word {ws : List Wr} (shows : Shows ρ ws m) (hold : F.Hold ρ)
    (ok : ∀ w ∈ ws, w.ok = true) {x v : Exp} {k : Nat} (h : peek F ws x k = some v) :
    m.wordAt ((x.den ρ).toNat + k) = v.den ρ := by
  rw [peek, Option.map_eq_some_iff] at h
  obtain ⟨s, read, rfl⟩ := h
  rw [Exp.den_joinS, fetch_sound hold ok read, Memory.wordAt, Memory.read_eq_map]
  congr 1
  exact List.map_congr_left fun _ _ => shows.bytes _

theorem Shows.text {ws : List Wr} (shows : Shows ρ ws m) (hold : F.Hold ρ)
    (ok : ∀ w ∈ ws, w.ok = true) {x s : Exp} {k n : Nat} (h : fetch F ws x k n = some s) :
    (m.read ((x.den ρ).toNat + k) n).1 = s.str ρ := by
  rw [fetch_sound hold ok h, Memory.read_eq_map]
  exact List.map_congr_left fun _ _ => shows.bytes _

/-- Where the writes at fixed places end. -/
def top (ws : List Wr) : Nat :=
  ws.foldr (init := 0) fun w n =>
    bif w.base.isZero && Nat.blt 0 w.len then max (w.off + w.len) n else n

theorem Shows.top_le {ws : List Wr} (shows : Shows ρ ws m) : top ws ≤ m.size := by
  have holds := shows.holds
  clear shows
  induction ws with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    have rest := ih fun w h => holds w (List.mem_cons_of_mem _ h)
    change (bif _ then max (w.off + w.len) (top ws) else top ws) ≤ _
    cases fixed : w.base.isZero && Nat.blt 0 w.len with
    | false => exact rest
    | true =>
      rw [Bool.and_eq_true, Nat.blt_eq] at fixed
      have := holds w List.mem_cons_self
      rw [Bool.cond_true]
      omega

/-- The ranges cover the writes. -/
def covers (hull : List (Exp × Nat × Nat)) (ws : List Wr) : Bool :=
  ws.all fun w => hull.any fun r => r.1.beq w.base &&
    (Nat.ble r.2.1 w.off && Nat.ble (w.off + w.len) r.2.2)

/-- `j` lies in none of the ranges. -/
def Outside (ρ : Env) (j : Nat) : List (Exp × Nat × Nat) → Prop
  | [] => True
  | [r] => j < (r.1.den ρ).toNat + r.2.1 ∨ (r.1.den ρ).toNat + r.2.2 ≤ j
  | r :: rs => (j < (r.1.den ρ).toNat + r.2.1 ∨ (r.1.den ρ).toNat + r.2.2 ≤ j) ∧ Outside ρ j rs

private theorem Outside.apart {j : Nat} {hull : List (Exp × Nat × Nat)} (out : Outside ρ j hull) :
    ∀ r ∈ hull, j < (r.1.den ρ).toNat + r.2.1 ∨ (r.1.den ρ).toNat + r.2.2 ≤ j := by
  induction hull with
  | nil => intro r h; exact (List.not_mem_nil h).elim
  | cons r rs ih =>
    cases rs with
    | nil => exact List.forall_mem_cons.mpr ⟨out, fun _ h => (List.not_mem_nil h).elim⟩
    | cons => exact List.forall_mem_cons.mpr ⟨out.1, ih out.2⟩

/-- What the block did not write is as it was. -/
theorem Shows.frame {ws : List Wr} (after : Shows ρ ws m) (hull : List (Exp × Nat × Nat))
    (h : covers hull ws = true) : ∀ j, Outside ρ j hull → m.byteAt j = ρ.memory.byteAt j := by
  intro j out
  rw [after.bytes]
  rw [covers, List.all_eq_true] at h
  clear after
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨r, member, found⟩ := List.any_eq_true.mp (h w List.mem_cons_self)
    rw [Bool.and_eq_true, Bool.and_eq_true] at found
    have low := Nat.le_of_ble_eq_true found.2.1
    have high := Nat.le_of_ble_eq_true found.2.2
    have apart := out.apart r member
    rw [Exp.eq_of_beq found.1] at apart
    rw [overlay, ite_eq_right (by omega)]
    exact ih fun w member => h w (List.mem_cons_of_mem _ member)

theorem ok_all {ws : List Wr} (h : ws.all Wr.ok = true) : ∀ w ∈ ws, w.ok = true :=
  List.all_eq_true.mp h

theorem look_nil {fs : List SFunc} : ∀ p ∈ ([] : Entries), fs[p.1]? = some p.2 :=
  fun _ h => (List.not_mem_nil h).elim

theorem look_cons {fs : List SFunc} {i : Nat} {g : SFunc} {es : Entries} (h : fs[i]? = some g)
    (hs : ∀ p ∈ es, fs[p.1]? = some p.2) : ∀ p ∈ ((i, g) :: es : Entries), fs[p.1]? = some p.2 :=
  List.forall_mem_cons.mpr ⟨h, hs⟩

/-- `walk_sound` for a walk whose result `o` is written out. -/
theorem walk_run (hold : F.Hold ρ) {R : CallRule} {fs : List SFunc} {W : World} {k : Nat}
    {Q : End → Trace → Prop} {es : Entries} (look : ∀ p ∈ es, fs[p.1]? = some p.2)
    {gs : List SFunc} {f : SFunc} {S : List Exp} {ws : List Wr} {o : Out} (n : Nat)
    (ok : ws.all Wr.ok = true) (shows : Shows ρ ws m) (run : walk F es n gs f ⟨S, ws, 0, []⟩ = o)
    (goals : o.Goals R fs W ρ k Q) :
    SFunc.Under R fs W ρ.ctx gs ⟨S.map (Exp.den ρ) ++ ρ.tail, m, ρ.returnData⟩ f k Q :=
  walk_sound hold look n gs f (s := ⟨S, ws, 0, []⟩) (ok_all ok) shows (run ▸ goals)

/-! ## Strings, readable

A string is written out by these equations. The kernel must not find them itself, as it would
compare strings byte by byte. -/

theorem str_last {s : Exp} {a : Bytes} (h : s.str ρ = a ++ Exp.nil.str ρ) : s.str ρ = a := by
  rw [h, Exp.str_nil, List.append_nil]

theorem str_whole {x t : Exp} {y : U256} {b : Bytes} (h : x.den ρ = y) (rest : t.str ρ = b) :
    (Exp.seg x 0 32 t).str ρ = y.toBytes ++ b := by
  rw [Exp.str_seg, h, rest, List.drop_zero, List.take_of_length_le (Nat.le_refl 32)]

theorem str_start {x t : Exp} {y : U256} {n : Nat} {b : Bytes} (h : x.den ρ = y)
    (rest : t.str ρ = b) : (Exp.seg x 0 n t).str ρ = y.toBytes.take n ++ b := by
  rw [Exp.str_seg, h, rest, List.drop_zero]

theorem str_part {x t : Exp} {y : U256} {i n : Nat} {b : Bytes} (h : x.den ρ = y)
    (rest : t.str ρ = b) : (Exp.seg x i n t).str ρ = (y.toBytes.drop i).take n ++ b := by
  rw [Exp.str_seg, h, rest]

theorem str_const {c : Nat} {t : Exp} {i n : Nat} {a b : Bytes}
    (h : (c.toU256.toBytes.drop i).take n = a) (rest : t.str ρ = b) :
    (Exp.seg (.lit c) i n t).str ρ = a ++ b := by rw [Exp.str_seg, Exp.den, h, rest]

theorem str_mem_of {x t : Exp} {k n j : Nat} {b : Bytes} (h : (x.den ρ).toNat + k = j)
    (rest : t.str ρ = b) :
    (Exp.mem x k n t).str ρ = (ρ.memory.read j n).1 ++ b := by rw [Exp.str_mem, h, rest]

theorem str_data_of {x t : Exp} {k n j : Nat} {b : Bytes} (h : (x.den ρ).toNat + k = j)
    (rest : t.str ρ = b) :
    (Exp.data x k n t).str ρ = ρ.ctx.calldata.sliceD j n 0 ++ b := by rw [Exp.str_data, h, rest]

theorem den_keccak_of {s : Exp} {b : Bytes} (h : s.str ρ = b) :
    (Exp.keccak s).den ρ = b.keccak := by rw [Exp.den, h]

theorem den_join_of {s : Exp} {b : Bytes} (h : s.str ρ = b) :
    (Exp.join s).den ρ = Bytes.toU256 b := by rw [Exp.den, h]

theorem rewrite {α : Type} {x y : α} (P : α → Prop) (h : x = y) (p : P y) : P x := h ▸ p

/-! ## The tactic -/

/-- What a goal says of the bytes that were not written. -/
register_option sym.ranges : Bool := {
  defValue := false
  descr := "keep the bytes between two places that were written, and not only those around all of them"
}

deriving instance Lean.ToExpr for Bin
deriving instance Lean.ToExpr for Exp
deriving instance Lean.ToExpr for Wr
deriving instance Lean.ToExpr for St
deriving instance Lean.ToExpr for Facts

/-- What a walk found, without the code that is left. -/
inductive Shape
  | leaf (s : St)
  | goto (s : St) (i : Nat)
  | returned (s : St)
  | stuck (s : St)
  | fork (c : Exp) (zero succ : Shape)

def Out.shape : Out → Shape
  | .leaf s _ _ => .leaf s
  | .goto s i _ => .goto s i
  | .returned s => .returned s
  | .stuck s => .stuck s
  | .fork c x y => .fork c x.shape y.shape

/-- The entries a tree jumps to or calls. -/
def calls : SFunc → List Nat
  | .branch f g => calls f ++ calls g
  | .branchTo f i => i :: calls f
  | .next _ f | .dest f | .pcAt _ f => calls f
  | .jump i => [i]
  | .callNext i f => i :: calls f
  | _ => []

/-- No way from the entry `i` is longer than `n` entries, so none is a loop. -/
def tame (fs : List SFunc) (stop : List Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, i => !stop.contains i && match fs[i]? with
    | some g => (calls g).eraseDups.all (tame fs stop n)
    | none => false

/-- The entries without loops that `todo` leads to. -/
def reach (fs : List SFunc) (stop : List Nat) : Nat → List Nat → List Nat → List Nat
  | 0, found, _ => found
  | _, found, [] => found
  | n + 1, found, i :: todo =>
    if found.contains i || !tame fs stop 12 i then reach fs stop n found todo
    else reach fs stop n (i :: found) (((fs[i]?.map calls).getD []).eraseDups ++ todo)

/-- The entries where a walk waits. -/
def Out.gotos : Out → List Nat
  | .goto _ i _ => [i]
  | .fork _ x y => x.gotos ++ y.gotos
  | _ => []

/-- The entries that the walk from `s` through `f` asks for, but for `stop`; `n` bounds the search. A
walk that decides its branches meets few of the entries that `reach` finds. -/
def asked (F : Facts) (fs : List SFunc) (stop : List Nat) (gs : List SFunc) (f : SFunc) (s : St) :
    Nat → List Nat → List Nat
  | 0, found => found
  | n + 1, found =>
    let es := found.filterMap fun i => fs[i]?.map (i, ·)
    match ((walk F es 64 gs f s).gotos.filter fun i => !found.contains i && !stop.contains i).eraseDups with
    | [] => found
    | new => asked F fs stop gs f s n (new ++ found)

open Lean Meta Elab Tactic

namespace Tac

/-- The atoms met so far. -/
abbrev AtomM := StateRefT (Array Expr) MetaM

def atom (e : Expr) : AtomM Exp := do
  let atoms ← get
  match atoms.findIdx? (· == e) with
  | some i => return .var i
  | none => modify (·.push e); return .var atoms.size

def binNames : List (Name × Bin) :=
  [(``U256.eqCheck, .eq), (``U256.ltCheck, .lt), (``U256.gtCheck, .gt), (``U256.sltCheck, .slt),
   (``U256.sgtCheck, .sgt), (``U256.and, .and), (``U256.or, .or), (``U256.xor, .xor),
   (``U256.signextend, .signextend), (``HAdd.hAdd, .add), (``HSub.hSub, .sub), (``HMul.hMul, .mul),
   (``HDiv.hDiv, .div), (``U256.sdiv, .sdiv), (``HMod.hMod, .mod), (``U256.smod, .smod)]

/-- A closed natural number. -/
def nat? (e : Expr) : Option Nat :=
  match e.nat? with
  | some n => some n
  | none => match e with
    | .lit (.natVal n) => some n
    | _ => none

def word? (e : Expr) : Option Nat :=
  match e.getAppFnArgs with
  | (``Nat.toU256, #[n]) => nat? n
  | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => some n
  | _ => none

mutual
/-- A word as an expression over the atoms, `m` being the memory now. -/
partial def reify (m : Expr) (e : Expr) : AtomM Exp := do
  if let some n := word? e then return .lit n
  let (f, args) := e.getAppFnArgs
  if f == ``Memory.wordAt && args.size == 2 && args[0]! == m then
    if let some (x, k) ← place m args[1]! then return .word x k
  if f == ``HAdd.hAdd && args.size == 6 then
    if let some n := word? args[5]! then return .plus (← reify m args[4]!) n
  if args.size ≥ 2 then
    if let some o := binNames.lookup f then
      let x ← reify m args[args.size - 2]!
      let y := args[args.size - 1]!
      if o matches .eq then if let some 0 := word? y then return .iszero x
      return .bin o x (← reify m y)
  atom e
/-- An address `x.toNat + k`, or a constant. -/
partial def place (m : Expr) (e : Expr) : AtomM (Option (Exp × Nat)) := do
  if let some n := nat? e then return some (.lit 0, n)
  match e.getAppFnArgs with
  | (``U256.toNat, #[x]) => return some (← reify m x, 0)
  | (``HAdd.hAdd, #[_, _, _, _, x, k]) =>
    match x.getAppFnArgs, nat? k with
    | (``U256.toNat, #[x]), some k => return some (← reify m x, k)
    | _, _ => return none
  | _ => return none
end

/-! ### Printing -/

structure Frame where
  lctx : LocalContext
  insts : LocalInstances
  ρ : Expr
  atoms : Array Expr
  memory : Expr
  returnData : Expr
  ctx : Expr
  /-- A constant is written as the number that it is, and as its bytes in a string. -/
  numerals : Bool

/-- A string that is written as an unknown at first. `raw` is what the walk gives, `shown` is what a
prover sees, `same` proves `raw = shown`. -/
structure Hole where
  exp : Exp
  word : Bool
  unknown : Expr
  raw : Expr
  shown : Expr
  same : Expr

/-- The strings met so far. -/
abbrev HoleM := StateRefT (Array Hole) MetaM

def fill (holes : Array Hole) (by_ : Hole → Expr) (e : Expr) : Expr :=
  if !e.hasExprMVar then e else
  e.replace fun t => if t.isMVar then (holes.find? (·.unknown == t)).map by_ else none

/-- From a proof of `T` with the strings as shown, a proof of `T` with them raw; or the reverse. -/
def transport (holes : Array Hole) (T p : Expr) (toRaw : Bool) : MetaM Expr := do
  let mut p := p
  let mut done : Array Expr := #[]
  let used := holes.filter fun h => (T.find? (· == h.unknown)).isSome
  for h in used do
    let body := fill used (e := T) fun g =>
      if g.unknown == h.unknown then g.unknown
      else if done.contains g.unknown == toRaw then g.raw else g.shown
    let ty := if h.word then mkConst ``U256 else mkConst ``Bytes
    let P := Expr.lam `x ty (body.abstract #[h.unknown]) .default
    let (x, y, same) ← if toRaw then pure (h.raw, h.shown, h.same)
      else pure (h.shown, h.raw, ← mkEqSymm h.same)
    p := mkAppN (mkConst ``rewrite) #[ty, x, y, P, same, p]
    done := done.push h.unknown
  return p

def hex (n : Nat) : Expr := mkNatLit n

def toNat (x : Expr) : Expr := mkApp (mkConst ``U256.toNat) x

/-- `a ++ b`, at the type `Bytes`. -/
def append (a b : Expr) : Expr :=
  let bytes := mkConst ``Bytes
  mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) bytes bytes bytes
    (mkApp2 (mkConst ``instHAppendOfAppend [0]) bytes
      (mkApp (mkConst ``List.instAppend [0]) (mkConst ``UInt8))) a b

/-- The bytes of a constant. -/
def bytesOf (n i k : Nat) : MetaM Expr := do
  let byte := mkConst ``UInt8
  mkListLit byte (← ((n.toU256.toBytes.drop i).take k).mapM fun b => mkNumeral byte b.toNat)

mutual
partial def den (F : Frame) : Exp → HoleM Expr
  | .lit n => return mkApp (mkConst ``Nat.toU256) (hex n)
  | .var i => return F.atoms[i]!
  | .plus x k => do mkAppM ``HAdd.hAdd #[← den F x, mkApp (mkConst ``Nat.toU256) (hex k)]
  | .iszero x => do mkAppM ``U256.eqCheck #[← den F x, ← mkNumeral (mkConst ``U256) 0]
  | .not x => do mkAppM ``Complement.complement #[← den F x]
  | .clz x => do mkAppM ``Nat.toU256 #[← mkAppM ``U256.leadingZeros #[← den F x]]
  | .bin o x' y' => do
    let x ← den F x'
    let y ← den F y'
    match o with
    | .shl => mkAppM ``HShiftLeft.hShiftLeft #[y, ← number F x']
    | .shr => mkAppM ``HShiftRight.hShiftRight #[y, ← number F x']
    | .sar => mkAppM ``U256.arithmeticShiftRight #[y, ← number F x']
    | .byte => return (mkApp3 (mkConst ``Bin.den) (toExpr Bin.byte) x y)
    | o => match binNames.find? (·.2.code == o.code) with
      | some (f, _) => mkAppM f #[x, y]
      | none => throwError "sym_run: no name for an operation"
  | .word x k => do mkAppM ``Memory.wordAt #[F.memory, ← addr F x k]
  | e@(.join _) | e@(.keccak _) => hole F e true
  | .calldata x => do mkAppM ``Bytes.toU256 #[← calldata F (← number F x) 32]
  | .calldatasize => do
    mkAppM ``Nat.toU256 #[← mkAppM ``List.length #[← mkAppM ``CallContext.calldata #[F.ctx]]]
  | .callvalue => mkAppM ``CallContext.value #[F.ctx]
  | .address => do mkAppM ``Address.toU256 #[← mkAppM ``CallContext.recipient #[F.ctx]]
  | .returndatasize => do mkAppM ``Nat.toU256 #[← mkAppM ``List.length #[F.returnData]]
  | _ => return mkApp (mkConst ``Nat.toU256) (hex 0)
/-- A word as a number. -/
partial def number (F : Frame) : Exp → HoleM Expr
  | .lit n => do if F.numerals then return hex (n % 2 ^ 256) else return toNat (← den F (.lit n))
  | x => return toNat (← den F x)
partial def calldata (F : Frame) (i : Expr) (n : Nat) : HoleM Expr := do
  let zero ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt8, mkRawNatLit 0, none]
  mkAppM ``List.sliceD #[← mkAppM ``CallContext.calldata #[F.ctx], i, hex n, zero]
partial def addr (F : Frame) (x : Exp) (k : Nat) : HoleM Expr := do
  if x.isZero then return hex k
  let x := toNat (← den F x)
  if k == 0 then return x else mkAppM ``HAdd.hAdd #[x, hex k]
/-- The unknown for a string, or for a word made of one. -/
partial def hole (F : Frame) (e : Exp) (word : Bool) : HoleM Expr := do
  if let some h := (← get).find? fun h => h.word == word && h.exp.beq e then return h.unknown
  let raw := mkApp2 (mkConst (if word then ``Exp.den else ``Exp.str)) F.ρ (toExpr e)
  let (shown, same) ← match e, word with
    | .keccak s, true => do
      let (b, h) ← string F s
      pure (mkApp (mkConst ``Bytes.keccak) b, mkApp4 (mkConst ``den_keccak_of) F.ρ (toExpr s) b h)
    | .join s, true => do
      let (b, h) ← string F s
      pure (mkApp (mkConst ``Bytes.toU256) b, mkApp4 (mkConst ``den_join_of) F.ρ (toExpr s) b h)
    | _, _ => string F e
  let unknown ← withLCtx F.lctx F.insts <|
    mkFreshExprMVar (mkConst (if word then ``U256 else ``Bytes)) .syntheticOpaque
  modify (·.push ⟨e, word, unknown, raw, shown, same⟩)
  return unknown
/-- A string as a prover sees it, with the proof. -/
partial def string (F : Frame) (s : Exp) : HoleM (Expr × Expr) := do
  let raw := mkApp2 (mkConst ``Exp.str) F.ρ (toExpr s)
  let (b, p) ← pieces F s
  let holes ← get
  let T := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bytes) raw b
  return (fill holes (·.shown) b, ← transport holes T (fill holes (·.raw) p) false)
/-- The pieces of a string, with the proof when the unknowns are raw. -/
partial def pieces (F : Frame) (s : Exp) : HoleM (Expr × Expr) := do
  let bytes := mkConst ``Bytes
  let nil := mkApp2 (mkConst ``Exp.str) F.ρ (mkConst ``Exp.nil)
  let next (a : Expr) (t : Exp) (proof : Expr → Expr → Expr) : HoleM (Expr × Expr) := do
    if t matches .nil then
      return (a, mkApp4 (mkConst ``str_last) F.ρ (toExpr s) a
        (proof nil (mkApp2 (mkConst ``Eq.refl [1]) bytes nil)))
    let (b, rest) ← pieces F t
    return (append a b, proof b rest)
  match s with
  | .seg x i n t => do
    if let (.lit c, true) := (x, F.numerals) then
      let a ← bytesOf c i n
      let h := mkApp2 (mkConst ``Eq.refl [1]) bytes a
      return ← next a t fun b rest =>
        mkAppN (mkConst ``str_const) #[F.ρ, hex c, toExpr t, hex i, hex n, a, b, h, rest]
    let y ← den F x
    let h := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``U256) y
    let whole := mkApp (mkConst ``U256.toBytes) y
    if i == 0 && n == 32 then
      next whole t fun b rest =>
        mkAppN (mkConst ``str_whole) #[F.ρ, toExpr x, toExpr t, y, b, h, rest]
    else if i == 0 && F.numerals then
      next (← mkAppM ``List.take #[hex n, whole]) t fun b rest =>
        mkAppN (mkConst ``str_start) #[F.ρ, toExpr x, toExpr t, y, hex n, b, h, rest]
    else
      next (← mkAppM ``List.take #[hex n, ← mkAppM ``List.drop #[hex i, whole]]) t fun b rest =>
        mkAppN (mkConst ``str_part) #[F.ρ, toExpr x, toExpr t, y, hex i, hex n, b, h, rest]
  | .mem x k n t => do
    let j ← addr F x k
    let h := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) j
    next (← mkAppM ``Prod.fst #[← mkAppM ``Memory.read #[F.memory, j, hex n]]) t fun b rest =>
      mkAppN (mkConst ``str_mem_of) #[F.ρ, toExpr x, toExpr t, hex k, hex n, j, b, h, rest]
  | .data x k n t => do
    let j ← addr F x k
    let h := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) j
    next (← calldata F j n) t fun b rest =>
      mkAppN (mkConst ``str_data_of) #[F.ρ, toExpr x, toExpr t, hex k, hex n, j, b, h, rest]
  | _ => return (nil, mkApp2 (mkConst ``Eq.refl [1]) bytes nil)
end

/-- A condition, as `Exp.Cond` says it. -/
partial def cond (F : Frame) : Exp → Bool → HoleM Expr
  | .iszero x, b => cond F x !b
  | .bin .eq x y, b => do sameness (← den F x) (← den F y) b
  | .bin .sub x y, b | .bin .xor x y, b => do sameness (← den F x) (← den F y) !b
  | .bin .lt x y, true => do mkAppM ``LT.lt #[← number F x, ← number F y]
  | .bin .lt x y, false => do mkAppM ``LE.le #[← number F y, ← number F x]
  | .bin .gt x y, true => do mkAppM ``LT.lt #[← number F y, ← number F x]
  | .bin .gt x y, false => do mkAppM ``LE.le #[← number F x, ← number F y]
  | x, b => do sameness (← den F x) (← mkNumeral (mkConst ``U256) 0) !b
where sameness (x y : Expr) (b : Bool) : HoleM Expr := do
  if b then mkEq x y else mkAppM ``Ne #[x, y]

/-! ### Reading the context -/

/-- The premises of a run, with their proofs. -/
structure Ctx where
  order : List ((Exp × Nat × Exp) × Expr) := []
  caps : List ((Exp × Nat) × Expr) := []
  cells : List ((Exp × Nat × Exp) × Expr) := []
  room : Option (Nat × Expr) := none
  flags : List (String × Expr) := []

def flagNames : List String := ["push0", "shifts", "mcopy", "clz"]

def readHyp (m limit tail ctx : Expr) (h : Expr) (c : Ctx) : AtomM Ctx := do
  let type ← instantiateMVars (← inferType h)
  match type.getAppFnArgs with
  | (``LE.le, #[nat, _, a, b]) =>
    unless nat.isConstOf ``Nat do return c
    if nat? b == some 1024 then
      match a.getAppFnArgs with
      | (``HAdd.hAdd, #[_, _, _, _, t, r]) =>
        if let some r := nat? r then
          if t.getAppFnArgs == (``List.length, #[mkConst ``U256, tail]) then
            return { c with room := some (r, h) }
      | _ => pure ()
    -- atoms are entered only for facts that are used
    let saved ← get
    if let some (x, k) ← place m a then
      if b == limit then return { c with caps := ((x, k), h) :: c.caps }
      if let some (y, 0) ← place m b then
        unless y.isZero do return { c with order := ((x, k, y), h) :: c.order }
    set saved
    return c
  | (``Eq, #[type, a, v]) =>
    if type.isConstOf ``U256 then
      match a.getAppFnArgs with
      | (``Memory.wordAt, #[m', i]) =>
        if m' == m then
          if let some (x, k) ← place m i then
            return { c with cells := ((x, k, ← reify m v), h) :: c.cells }
      | _ => pure ()
    else if type.isConstOf ``Bool && v.isConstOf ``Bool.true then
      if let .str _ n := a.getAppFn.constName then
        if n ∈ flagNames && (a.find? (· == ctx)).isSome then
          return { c with flags := (n, h) :: c.flags }
    return c
  | _ => return c

/-- The stack as named words and the rest. -/
partial def splitStack (e : Expr) : MetaM (List Expr × Expr) := do
  let e ← whnfR e
  match e.getAppFnArgs with
  | (``List.cons, #[_, x, xs]) =>
    let (ys, t) ← splitStack xs
    return (x :: ys, t)
  | (``HAppend.hAppend, #[_, _, _, _, xs, t]) =>
    let (ys, u) ← splitStack xs
    unless u.isAppOf ``List.nil do return ([], e)
    let (zs, t) ← splitStack t
    return (ys ++ zs, t)
  | _ => return ([], e)

/-- The words of the old memory in an expression. -/
partial def oldWords : Exp → List (Exp × Nat)
  | .word x k => (x, k) :: oldWords x
  | .plus x _ | .iszero x | .not x | .clz x | .join x | .keccak x | .calldata x => oldWords x
  | .bin _ x y | .seg x _ _ y | .mem x _ _ y | .data x _ _ y => oldWords x ++ oldWords y
  | _ => []

/-- The ranges written, one for each base. -/
def hullOf (ws : List Wr) : List (Exp × Nat × Nat) :=
  ws.foldl (init := []) fun hull w =>
    if hull.any (·.1.beq w.base) then
      hull.map fun r => if r.1.beq w.base then
        (r.1, min r.2.1 w.off, max r.2.2 (w.off + w.len)) else r
    else hull ++ [(w.base, w.off, w.off + w.len)]

/-- The ranges written, only adjacent ones as one. -/
def rangesOf (ws : List Wr) : List (Exp × Nat × Nat) :=
  ws.foldl (init := []) fun runs w =>
    let (near, far) := runs.partition fun r =>
      r.1.beq w.base && r.2.1 ≤ w.off + w.len && w.off ≤ r.2.2
    (w.base, near.foldl (min · ·.2.1) w.off, near.foldl (max · ·.2.2) (w.off + w.len)) :: far

/-- The ranges written, but for those that the words `cells` tell. -/
def textsOf (ws : List Wr) (cells : List (Exp × Nat)) : List (Exp × Nat × Nat) :=
  let told (x : Exp) (j : Nat) := cells.any fun (y, k) => y.beq x && k ≤ j && j < k + 32
  (rangesOf ws).filter fun (x, a, b) => (List.range' a (b - a)).any fun j => !told x j

/-- The goals that are left, some with a warning. -/
abbrev Left := Array (MVarId × Option MessageData)

abbrev LeafM := StateRefT Left HoleM

/-- The name of the fact on the word at `x + k`: `at_40` for the free pointer, `at_p`, `at_p_20` in
an object `p`. -/
def placeName (F : Frame) (x : Exp) (k : Nat) : HoleM Name := do
  let digits := String.ofList (Nat.toDigits 16 k)
  if x.isZero then return .mkSimple s!"at_{digits}"
  let .fvar p ← den F x | return `cell
  let p := (← p.getUserName).eraseMacroScopes
  return .mkSimple (if k == 0 then s!"at_{p}" else s!"at_{p}_{digits}")

/-- How a caller wants the walk and the goals. -/
structure Options where
  /-- The walk stops at the next jump destination. -/
  block : Bool := false
  /-- The walk goes into every entry that it comes to, so loops must be among the stops. -/
  ask : Bool := false
  /-- A goal has the lower bounds of the new memory's size too, every word is named `cell`, and a
  constant stays a word: `(Nat.toU256 n).toNat`, and `((Nat.toU256 n).toBytes.drop i).take k`. -/
  plain : Bool := false

/-- What is fixed during a run. -/
structure Run where
  facts : Facts
  F : Expr
  ρ : Expr
  hold : Expr
  frame : Frame
  limit : Expr
  tail : Expr
  R : Expr
  fs : Expr
  W : Expr
  k : Expr
  Q : Expr
  options : Options

def trace (r : Run) (hs : List Exp) (H : Expr) : HoleM Expr :=
  hs.foldrM (init := H) fun s H => do
    mkAppM ``List.cons #[← mkAppM ``Act.hash #[← hole r.frame s false], H]

/-- The entry `i` of the program, with the proof. -/
def entry (r : Run) (i : Nat) : MetaM (Expr × Expr) := do
  let lhs ← mkAppM ``GetElem?.getElem? #[r.fs, mkNatLit i]
  for d in ← getLCtx do
    if let some (_, a, b) := (← instantiateMVars d.type).eq? then
      if a == lhs then if let (``Option.some, #[_, g]) := b.getAppFnArgs then
        return (g, d.toExpr)
  let .ok e := Kernel.whnf (← getEnv) (← getLCtx) lhs | throwError "sym_run: no entry {i}"
  let (``Option.some, #[ty, g]) := e.getAppFnArgs | throwError "sym_run: no entry {i}"
  let g ← whnfR g
  return (g, ← mkEqRefl (mkApp2 (mkConst ``Option.some [.zero]) ty g))

/-- A new goal, with its strings shown; as a proof of the same with the strings raw. -/
def left (r : Run) (type : Expr) (why : Option MessageData) : LeafM Expr := do
  let holes ← getThe (Array Hole)
  let g ← withLCtx r.frame.lctx r.frame.insts <|
    mkFreshExprSyntheticOpaqueMVar (fill holes (·.shown) type)
  modifyThe Left (·.push (g.mvarId!, why))
  transport holes type g true

/-- The goal at the end of a path, and the proof of `Goals` there from it. `claim` is what is to be
shown of the state and the memory. -/
def leaf (r : Run) (conds : Array Expr) (s : St) (why : Option MessageData)
    (claim : Expr → Expr → HoleM Expr) :
    LeafM Expr := do
  let wsE := toExpr s.writes
  let mut places : List (Exp × Nat) := []
  for (x, k) in (s.writes.filter (·.len == 32)).map (fun w => (w.base, w.off)) ++
      r.facts.cells.map (fun t => (t.1, t.2.1)) ++ s.stack.flatMap oldWords do
    unless places.any fun p => p.1.beq x && p.2 == k do places := places ++ [(x, k)]
  let cells := places.filterMap fun (x, k) => match peek r.facts s.writes x k with
    | none | some (.join _) => none
    | some v => some (x, k, v)
  withLocalDeclD `m (mkConst ``Memory) fun m' => do
  let showsType := mkApp3 (mkConst ``Shows) r.ρ wsE m'
  withLocalDeclD `shows showsType fun shows => do
    let ok := mkApp2 (mkConst ``ok_all) wsE (← mkEqRefl (mkConst ``Bool.true))
    let mut types := #[(`size, ← mkAppM ``LE.le #[← mkAppM ``Memory.size #[m'], r.limit])]
    let mut proofs := #[mkApp4 (mkConst ``Shows.size) r.ρ wsE m' shows]
    if r.options.plain then
      types := types.push (`grown, ← mkAppM ``LE.le
        #[← mkAppM ``Memory.size #[r.frame.memory], ← mkAppM ``Memory.size #[m']])
      proofs := proofs.push (mkApp4 (mkConst ``Shows.grown) r.ρ wsE m' shows)
      let n := top s.writes
      unless n == 0 do
        types := types.push (`least, ← mkAppM ``LE.le #[mkNatLit n, ← mkAppM ``Memory.size #[m']])
        proofs := proofs.push (mkApp4 (mkConst ``Shows.top_le) r.ρ m' wsE shows)
    for (x, k, v) in cells do
      let name ← if r.options.plain then pure `cell else placeName r.frame x k
      types := types.push (name, ← mkEq (← mkAppM ``Memory.wordAt #[m', ← addr r.frame x k])
        (← den r.frame v))
      let peeked ← mkEqRefl (← mkAppOptM ``Option.some #[mkConst ``Exp, toExpr v])
      proofs := proofs.push (mkAppN (mkConst ``Shows.word) #[r.F, r.ρ, m', wsE, shows, r.hold, ok,
        toExpr x, toExpr v, mkNatLit k, peeked])
    for (x, a, b) in textsOf s.writes (cells.map fun (x, k, _) => (x, k)) do
      if let some str' := fetch r.facts s.writes x a (b - a) then
        let read ← mkAppM ``Memory.read #[m', ← addr r.frame x a, mkNatLit (b - a)]
        types := types.push (`text, ← mkEq (← mkAppM ``Prod.fst #[read]) (← hole r.frame str' false))
        let read ← mkEqRefl (← mkAppOptM ``Option.some #[mkConst ``Exp, toExpr str'])
        proofs := proofs.push (mkAppN (mkConst ``Shows.text) #[r.F, r.ρ, m', wsE, shows, r.hold, ok,
          toExpr x, toExpr str', mkNatLit a, mkNatLit (b - a), read])
    let hull := if sym.ranges.get (← getOptions) then
        (rangesOf s.writes).mergeSort fun r r' => r.2.1 ≤ r'.2.1
      else hullOf s.writes
    let frameType ← withLocalDeclD `j (mkConst ``Nat) fun j => do
      let out ← hull.mapM fun (x, a, b) => do
        mkAppM ``Or #[← mkAppM ``LT.lt #[j, ← addr r.frame x a],
          ← mkAppM ``LE.le #[← addr r.frame x b, j]]
      let same ← mkEq (← mkAppM ``Memory.byteAt #[m', j]) (← mkAppM ``Memory.byteAt #[r.frame.memory, j])
      let body ← match out.reverse with
        | [] => pure same
        | c :: cs => mkArrow (cs.foldl (fun c d => mkApp2 (mkConst ``And) d c) c) same
      mkForallFVars #[j] body
    types := types.push (`frame, frameType)
    let framed := mkAppN (mkConst ``Shows.frame) #[r.ρ, m', wsE, shows, toExpr hull,
      ← mkEqRefl (mkConst ``Bool.true)]
    proofs := proofs.push (if hull.isEmpty then .lam `j (mkConst ``Nat)
      (mkApp2 framed (.bvar 0) (mkConst ``True.intro)) .default else framed)
    let stack ← s.stack.foldrM (init := r.tail) fun x S => do mkAppM ``List.cons #[← den r.frame x, S]
    let mut goalType ← claim (mkApp3 (mkConst ``Core.mk) stack m' r.frame.returnData) m'
    for (n, t) in types.reverse do goalType := .forallE n t goalType .default
    let type ← mkForallFVars (conds.push m') goalType
    let g ← left r type why
    let proof := mkAppN (mkAppN g (conds.push m')) proofs
    mkLambdaFVars #[m', shows] proof

/-- `SFunc.Ends`, or `SFunc.Under` in a routine with callers. -/
def going (r : Run) (s : St) (gs : List Expr) (f : Expr) (core : Expr) : HoleM Expr := do
  let Q ← if s.hashed.isEmpty then pure r.Q else
    withLocalDeclD `e (mkConst ``End) fun e =>
    withLocalDeclD `H (mkConst ``Trace) fun H => do
      mkLambdaFVars #[e, H] (mkApp2 r.Q e (← trace r s.hashed H)).headBeta
  let k ← mkAppM ``HSub.hSub #[r.k, mkNatLit s.cost]
  if gs.isEmpty then
    return mkAppN (mkConst ``SFunc.Ends) #[r.R, r.fs, r.W, r.frame.ctx, core, f, k, Q]
  return mkAppN (mkConst ``SFunc.Under) #[r.R, r.fs, r.W, r.frame.ctx,
    ← mkListLit (mkConst ``SFunc) gs, core, f, k, Q]

/-- The code ends with `e`. -/
def ended (r : Run) (s : St) (e : Expr) : HoleM Expr := do
  return mkApp2 (mkConst ``And) (← mkAppM ``LT.lt #[mkNatLit s.cost, r.k])
    (mkApp2 r.Q e (← trace r s.hashed (← mkAppOptM ``List.nil #[mkConst ``Act]))).headBeta

def head (e : Expr) : MetaM Expr := do
  let .ok e := Kernel.whnf (← getEnv) (← getLCtx) e | throwError "sym_run: the walk is stuck"
  return e

/-- The code of the callers. -/
partial def callers (e : Expr) : MetaM (List Expr) := do
  match (← head e).getAppFnArgs with
  | (``List.cons, #[_, g, gs]) => return (← whnfR g) :: (← callers gs)
  | _ => return []

/-- Says why the walk stopped inside straight code. -/
def explain (r : Run) (s : St) (f : Expr) : HoleM (Option MessageData) := do
  if let (``SFunc.next, #[n, _]) := f.getAppFnArgs then
    if let (``NextOp.plain, #[op]) := n.getAppFnArgs then
      if op.isConstOf ``PlainOp.gas then return none
    let top ← (s.stack.take 3).mapM fun x => return fill (← get) (·.shown) (← den r.frame x)
    return m!"sym_run stopped at `{n}` on {top}: an address not known to be within the limit, \
      a length that is not a constant, or an instruction without a rule"
  return none

/-- The result of the walk with the code that is left, read off the walk itself; and the proof of
`Goals` from one goal at the end of each path. -/
partial def finish (r : Run) (conds : Array Expr) (e : Expr) :
    Shape → LeafM (Expr × Expr)
  | .leaf s => do
    let #[_, f, gs] := (← head e).getAppArgs | throwError "sym_run: the walk has no leaf here"
    let f ← whnfR f
    let gs ← callers gs
    let why ← explain r s f
    return (mkApp3 (mkConst ``Out.leaf) (toExpr s) f (← mkListLit (mkConst ``SFunc) gs),
      ← leaf r conds s why fun core _ => going r s gs f core)
  | .goto s i => do
    let #[_, _, gs] := (← head e).getAppArgs | throwError "sym_run: the walk has no jump here"
    let gs ← callers gs
    let gsE ← mkListLit (mkConst ``SFunc) gs
    let (g, there) ← entry r i
    let get ← mkAppM ``GetElem?.getElem? #[r.fs, mkNatLit i]
    let sE := toExpr s
    let Q ← withLocalDeclD `e (mkConst ``End) fun e =>
      withLocalDeclD `H (mkConst ``Trace) fun H => do
        mkLambdaFVars #[e, H] (mkApp2 r.Q e (← mkAppM ``HAppend.hAppend
          #[← mkAppM ``traceOf #[r.ρ, toExpr s.hashed], H]))
    let k ← mkAppM ``HSub.hSub #[r.k, mkNatLit s.cost]
    let proof ← leaf r conds s none fun core _ => going r s gs g core
    let proof ← lambdaTelescope proof fun xs p => do
      let P ← withLocalDeclD `g (mkConst ``SFunc) fun x => do
        mkLambdaFVars #[x] (mkApp2 (mkConst ``And) (← mkEq get (← mkAppM ``Option.some #[x]))
          (mkAppN (mkConst ``SFunc.Under) #[r.R, r.fs, r.W, r.frame.ctx, gsE,
            mkApp3 (mkConst ``St.core) r.ρ sE xs[0]!, x, k, Q]))
      let (``And, #[A, B]) := (mkApp P g).headBeta.getAppFnArgs | throwError "sym_run: internal"
      mkLambdaFVars xs (mkApp4 (mkConst ``Exists.intro [1]) (mkConst ``SFunc) P g
        (mkApp4 (mkConst ``And.intro) A B there p))
    return (mkApp3 (mkConst ``Out.goto) sE (mkNatLit i) gsE, proof)
  | .returned s => do
    return (mkApp (mkConst ``Out.returned) (toExpr s),
      ← leaf r conds s none fun core _ => ended r s (mkApp (mkConst ``End.returned) core))
  | .stuck s => do
    let type ← mkForallFVars conds (← ended r s (mkConst ``End.stuck))
    let g ← left r type none
    return (mkApp (mkConst ``Out.stuck) (toExpr s), mkAppN g conds)
  | .fork c x y => do
    let #[_, zero, succ] := (← head e).getAppArgs | throwError "sym_run: the walk has no fork here"
    let side (e : Expr) (o : Shape) (b : Bool) := do
      withLocalDeclD `h (← cond r.frame c b) fun h => do
        let (o, p) ← finish r (conds.push h) e o
        return (o, ← mkLambdaFVars #[h] p)
    let (o, p) ← side zero x false
    let (o', p') ← side succ y true
    let goals (o : Expr) := mkAppN (mkConst ``Out.Goals) #[r.R, r.fs, r.W, r.ρ, r.k, r.Q, o]
    let cE := toExpr c
    let condE (b : Bool) := mkApp3 (mkConst ``Exp.Cond) r.ρ cE (toExpr b)
    return (mkApp3 (mkConst ``Out.fork) cE o o', mkApp4 (mkConst ``And.intro)
      (← mkArrow (condE false) (goals o)) (← mkArrow (condE true) (goals o')) p p')

unsafe def evalShapeUnsafe (e : Expr) : MetaM Shape :=
  evalExpr Shape (mkConst ``Shape) (mkApp (mkConst ``Out.shape) e)
@[implemented_by evalShapeUnsafe] opaque evalShape (e : Expr) : MetaM Shape

unsafe def evalReachUnsafe (fs f : Expr) (stop : List Nat) : MetaM (List Nat) := do
  let nats ← mkAppM ``List #[mkConst ``Nat]
  evalExpr (List Nat) nats (mkApp5 (mkConst ``reach) fs (toExpr stop) (mkNatLit 1000) (toExpr ([] : List Nat))
    (mkApp (mkConst ``calls) f))
@[implemented_by evalReachUnsafe] opaque evalReach (fs f : Expr) (stop : List Nat) : MetaM (List Nat)

unsafe def evalAskedUnsafe (F fs gs f s : Expr) (stop : List Nat) : MetaM (List Nat) := do
  let nats ← mkAppM ``List #[mkConst ``Nat]
  evalExpr (List Nat) nats (mkAppN (mkConst ``asked)
    #[F, fs, toExpr stop, gs, f, s, mkNatLit 64, toExpr ([] : List Nat)])
@[implemented_by evalAskedUnsafe]
opaque evalAsked (F fs gs f s : Expr) (stop : List Nat) : MetaM (List Nat)

/-- The entries the walk goes into, with their place in the program: those that it asks for, or those
that `fs'` leads to without loops. -/
def entries (r : Run) (fs' : List Expr) (stop : List Nat) (asks : Option (MetaM (List Nat))) :
    MetaM (Expr × Expr) := do
  let mut is : List Nat := []
  if let some asks := asks then is ← asks
  else unless r.fs.hasFVar do
    for f in fs' do is := is ++ (← evalReach r.fs f stop).filter (!is.contains ·)
  let mut es ← mkAppOptM ``List.nil #[← mkAppM ``Prod #[mkConst ``Nat, mkConst ``SFunc]]
  let mut proof := mkApp (mkConst ``look_nil) r.fs
  for i in is do
    let (g, h) ← entry r i
    proof := mkAppN (mkConst ``look_cons) #[r.fs, mkNatLit i, g, es, h, proof]
    es ← mkAppM ``List.cons #[← mkAppM ``Prod.mk #[mkNatLit i, g], es]
  return (es, proof)

/-- A side condition on the bound of the memory: a hypothesis, or by evaluation. -/
def side (p : Expr) : MetaM Expr := do
  for d in ← getLCtx do
    if (← instantiateMVars d.type) == p then return d.toExpr
  try mkDecideProof p catch _ => throwError "sym_run: no hypothesis{indentExpr p}"

def binders : Expr → List Name
  | .forallE n _ b _ => n :: binders b
  | _ => []

/-- The tactic, with the goals that are left and why the walk stopped there. -/
def run (options : Options) (stop : List Nat) (goal : MVarId) :
    MetaM (List (MVarId × Option MessageData)) := goal.withContext do
  let target ← instantiateMVars (← whnfR (← goal.getType))
  let (R, fs, W, ctx, gs, a, f, k, Q) ← match target.getAppFnArgs with
    | (``SFunc.Ends, #[R, fs, W, ctx, a, f, k, Q]) =>
      pure (R, fs, W, ctx, ← mkListLit (mkConst ``SFunc) [], a, f, k, Q)
    | (``SFunc.Under, #[R, fs, W, ctx, gs, a, f, k, Q]) => pure (R, fs, W, ctx, gs, a, f, k, Q)
    | _ => throwError "sym_run: the goal is not `SFunc.Ends`{indentExpr target}"
  let (``Core.mk, #[S, m, rd]) := (← whnfR a).getAppFnArgs
    | throwError "sym_run: the state is not written out{indentExpr a}"
  let (words, tail) ← splitStack S
  let mut bound := none
  for d in ← getLCtx do
    if let (``LE.le, #[_, _, s, l]) := (← instantiateMVars d.type).getAppFnArgs then
      if s.getAppFnArgs == (``Memory.size, #[m]) then bound := some (l, d.toExpr)
  let some (limit, size) := bound | throwError "sym_run: no hypothesis `{m}.size ≤ _`"
  let ((stack, c), atoms) ← StateRefT'.run (s := #[]) do
    let stack ← words.mapM (reify m)
    let mut c : Ctx := {}
    for d in ← getLCtx do
      unless d.isImplementationDetail do c ← readHyp m limit tail ctx d.toExpr c
    return (stack, c)
  let (room, roomy) ← match c.room with
    | some r => pure r
    | none => do
      unless tail.isAppOf ``List.nil do throwError "sym_run: no hypothesis `{tail}.length + _ ≤ 1024`"
      pure (1024, ← mkAppM ``Nat.le_refl #[mkNatLit 1024])
  let flag (n : String) := (c.flags.lookup n).isSome
  let facts : Facts := ⟨c.order.map (·.1), c.caps.map (·.1), c.cells.map (·.1), room, flag "push0", flag "shifts",
    flag "mcopy", flag "clz", options.block⟩
  let F := toExpr facts
  let word := mkConst ``U256
  let vars ← mkListLit word atoms.toList
  let ρ := mkAppN (mkConst ``Env.mk) #[vars, tail, m, rd, ctx, limit]
  -- the facts hold
  let mut order := mkApp (mkConst ``order_nil) ρ
  let mut ts : List (Exp × Nat × Exp) := []
  for ((x, k, y), h) in c.order.reverse do
    order := mkAppN (mkConst ``order_cons) #[ρ, toExpr x, toExpr y, mkNatLit k, toExpr ts, h, order]
    ts := (x, k, y) :: ts
  let mut caps := mkApp (mkConst ``caps_nil) ρ
  let mut us : List (Exp × Nat) := []
  for ((x, k), h) in c.caps.reverse do
    caps := mkAppN (mkConst ``caps_cons) #[ρ, toExpr x, mkNatLit k, toExpr us, h, caps]
    us := (x, k) :: us
  let mut cells := mkApp (mkConst ``cells_nil) ρ
  let mut vs : List (Exp × Nat × Exp) := []
  for ((x, k, v), h) in c.cells.reverse do
    cells := mkAppN (mkConst ``cells_cons) #[ρ, toExpr x, toExpr v, mkNatLit k, toExpr vs, h, cells]
    vs := (x, k, v) :: vs
  let words ← side (← mkAppM ``Dvd.dvd #[mkNatLit 32, limit])
  let small ← side (← mkAppM ``LT.lt #[limit, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 256]])
  let opcodes := mkApp (mkConst ``Jaune.ForkRules.opcodes) (← mkAppM ``BlockContext.rules
    #[← mkAppM ``CallContext.block #[ctx]])
  let flags ← flagNames.mapM fun n => do
    let on := toExpr (flag n)
    let want ← mkEq (← mkProjection opcodes (.mkSimple n)) (mkConst ``Bool.true)
    let given ← mkEq on (mkConst ``Bool.true)
    match c.flags.lookup n with
    | some h => return Expr.lam `h given h .default
    | none => withLocalDeclD `h given fun h => do
      mkLambdaFVars #[h] (mkApp2 (mkConst ``False.elim [.zero]) want
        (mkApp (mkConst ``Bool.false_ne_true) h))
  let hold := mkAppN (mkConst ``Facts.Hold.mk) (#[F, ρ, order, caps, cells, roomy, words, small] ++ flags)
  -- the walk
  let r : Run := { facts, F, ρ, hold, limit, tail, R, fs, W, k, Q,
                   frame := ⟨← getLCtx, ← getLocalInstances, ρ, atoms, m, rd, ctx, !options.plain⟩, options }
  let (es, look) ← entries r (f :: (← callers gs)) stop <|
    if options.ask then some (evalAsked F fs gs f (toExpr (St.mk stack [] 0 [])) stop) else none
  let fuel := mkNatLit 64
  let walked := mkAppN (mkConst ``walk) #[F, es, fuel, gs, f, toExpr (St.mk stack [] 0 [])]
  let shape ← evalShape walked
  let (((o, proof), goals), holes) ← ((finish r #[] walked shape).run #[]).run #[]
  let proof := fill holes (·.raw) proof
  let runs ← mkAuxLemma [] (← mkEq walked o) (← mkEqRefl o)
  -- The hint keeps the kernel from comparing the expressions of this run with those of the last one.
  goal.assign <| ← flip mkExpectedTypeHint (← goal.getType) (mkAppN (mkConst ``walk_run) #[F, ρ, m, hold, R, fs, W, k, Q, es, look, gs, f,
    toExpr stack, toExpr ([] : List Wr), o, fuel, ← mkEqRefl (mkConst ``Bool.true),
    mkApp2 (mkConst ``shows_nil) ρ size, mkConst runs, proof])
  List.flatten <$> goals.toList.mapM fun (g, why) => do
    let type ← g.getType
    let names ← (binders type).mapM fun n => do
      if [`m, `h, `frame].contains n then
        return (← getLCtx).getUnusedName n
      return n
    let g := (← g.introN names.length names).2
    unless (← g.getType).isAppOf ``And do return [(g, why)]
    return (← g.constructor).map (·, why)

end Tac

/-- Leaves the goals of the run that `omega` cannot close: it closes the budgets, and the paths that
cannot be. -/
def runMain (block : Bool) (stop : List Nat) : TacticM Unit := do
  let goals ← Tac.run { block } stop (← getMainGoal)
  let left ← goals.filterMapM fun (g, why) => do
    let rest ← try Tactic.run g (evalTactic (← `(tactic| omega))) catch _ => pure [g]
    if rest.isEmpty then return none
    if let some why := why then logWarning why
    return some g
  replaceMainGoal left

/-- Runs the code of a goal `SFunc.Ends ..`; see the head of this module. -/
elab "sym_run" stop:(" -[" num,* "]")? : tactic => do
  match stop with
  | some stop => runMain false (stop.raw[1].getSepArgs.toList.filterMap (·.isNatLit?))
  | none => runMain false []

/-- `sym_run`, up to the next jump destination. -/
elab "sym_block" : tactic => runMain true []

end Blanc.Lift.Sym
