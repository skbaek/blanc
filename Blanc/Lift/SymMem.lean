import Blanc.Lift.SymExp

/-!
# Symbolic memory

A memory is described by the writes since the block began, newest first, over the memory at the
beginning (`overlay`). What a caller knows of the memory at the beginning is given the same way, as
writes that change nothing. `fetch` reads a range as a string, `Facts.below` and `Facts.capped`
decide the order of addresses.
-/

namespace Blanc.Lift.Sym

open Jaune

/-! ## Order -/

/-- What is known of the variables: `(x, c, y)` in `order` says `x + c ≤ y`, `(x, c)` in `caps` says
`x + c ≤ limit`. `room` words fit above the unnamed rest of the stack. The flags are the opcodes a
fork may lack. -/
structure Facts where
  order : List (Exp × Nat × Exp)
  caps : List (Exp × Nat)
  room : Nat
  push0 : Bool
  shifts : Bool
  mcopy : Bool
  clz : Bool

/-- The facts hold. -/
structure Facts.Hold (F : Facts) (ρ : Env) : Prop where
  order : ∀ t ∈ F.order, (t.1.den ρ).toNat + t.2.1 ≤ (t.2.2.den ρ).toNat
  caps : ∀ t ∈ F.caps, (t.1.den ρ).toNat + t.2 ≤ ρ.limit
  room : ρ.tail.length + F.room ≤ 1024
  words : 32 ∣ ρ.limit
  small : ρ.limit < 2 ^ 256
  push0 : F.push0 = true → ρ.ctx.block.rules.opcodes.push0 = true
  shifts : F.shifts = true → ρ.ctx.block.rules.opcodes.shifts = true
  mcopy : F.mcopy = true → ρ.ctx.block.rules.opcodes.mcopy = true
  clz : F.clz = true → ρ.ctx.block.rules.opcodes.clz = true

def Exp.isZero : Exp → Bool
  | .lit n => Nat.beq n 0
  | _ => false

/-- `x + a ≤ y + b`, by at most `fuel` order facts. -/
def Facts.below (F : Facts) : Nat → Exp → Nat → Exp → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, x, a, y, b =>
    (Nat.ble a b && (x.isZero || x.beq y)) ||
      F.order.any fun t => t.1.beq x && F.below fuel t.2.2 (a - t.2.1) y (b + (t.2.1 - a))

/-- `x + a ≤ limit`, by at most `fuel` facts. -/
def Facts.capped (F : Facts) : Nat → Exp → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, x, a =>
    (F.caps.any fun t => t.1.beq x && Nat.ble a t.2) ||
      F.order.any fun t => t.1.beq x && F.capped fuel t.2.2 (a - t.2.1)

theorem Facts.below_sound {F : Facts} {ρ : Env} (hold : F.Hold ρ) :
    ∀ {fuel : Nat} {x y : Exp} {a b : Nat}, F.below fuel x a y b = true →
      (x.den ρ).toNat + a ≤ (y.den ρ).toNat + b := by
  intro fuel
  induction fuel with
  | zero => intro x y a b h; cases h
  | succ fuel ih =>
    intro x y a b h
    rw [Facts.below, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with ⟨le, zero | same⟩ | ⟨t, member, h⟩
    · have le := Nat.le_of_ble_eq_true le
      cases x <;> simp only [Exp.isZero, Bool.false_eq_true, Nat.beq_eq] at zero
      subst zero
      have : (Exp.den ρ (.lit 0)).toNat = 0 := by rw [Exp.den]; rfl
      omega
    · have le := Nat.le_of_ble_eq_true le
      rw [Exp.eq_of_beq same]
      omega
    · rw [Bool.and_eq_true] at h
      have fact := hold.order t member
      have rest := ih h.2
      rw [Exp.eq_of_beq h.1] at fact
      omega

theorem Facts.capped_sound {F : Facts} {ρ : Env} (hold : F.Hold ρ) :
    ∀ {fuel : Nat} {x : Exp} {a : Nat}, F.capped fuel x a = true →
      (x.den ρ).toNat + a ≤ ρ.limit := by
  intro fuel
  induction fuel with
  | zero => intro x a h; cases h
  | succ fuel ih =>
    intro x a h
    rw [Facts.capped, Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h
    rcases h with ⟨t, member, h⟩ | ⟨t, member, h⟩ <;> rw [Bool.and_eq_true] at h
    · have fact := hold.caps t member
      have le := Nat.le_of_ble_eq_true h.2
      rw [Exp.eq_of_beq h.1] at fact
      omega
    · have fact := hold.order t member
      have rest := ih h.2
      rw [Exp.eq_of_beq h.1] at fact
      omega

/-- How many facts an order may take: an object below another below the free pointer. -/
abbrev depth : Nat := 4

/-! ## Strings -/

/-- One string after another. -/
def Exp.app : Exp → Exp → Exp
  | .seg x i n t, u => .seg x i n (t.app u)
  | .mem x k n t, u => .mem x k n (t.app u)
  | _, u => u

theorem Exp.str_app (ρ : Env) (s u : Exp) : (s.app u).str ρ = s.str ρ ++ u.str ρ := by
  induction s with
  | seg x i n t _ ih => simp only [Exp.app, Exp.str_seg, ih, List.append_assoc]
  | mem x k n t _ ih => simp only [Exp.app, Exp.str_mem, ih, List.append_assoc]
  | _ => rfl

/-- `n` bytes from byte `i`, for pieces that lie inside their words. -/
def Exp.slice : Exp → Nat → Nat → Exp
  | .seg x j l t, i, n =>
    bif Nat.beq n 0 then .nil
    else bif Nat.ble l i then t.slice (i - l) n
    else bif Nat.ble n (l - i) then .seg x (j + i) n .nil
    else .seg x (j + i) (l - i) (t.slice 0 (n - (l - i)))
  | .mem x k l t, i, n =>
    bif Nat.beq n 0 then .nil
    else bif Nat.ble l i then t.slice (i - l) n
    else bif Nat.ble n (l - i) then .mem x (k + i) n .nil
    else .mem x (k + i) (l - i) (t.slice 0 (n - (l - i)))
  | _, _, _ => .nil

/-- The length of a string whose pieces lie inside their words, or `none`. -/
def Exp.size : Exp → Option Nat
  | .nil => some 0
  | .seg _ i n t => bif Nat.ble (i + n) 32 then t.size.map (n + ·) else none
  | .mem _ _ n t => t.size.map (n + ·)
  | _ => none

theorem Exp.length_str (ρ : Env) {s : Exp} : ∀ {n : Nat}, s.size = some n → (s.str ρ).length = n := by
  induction s with
  | nil => intro n h; cases h; rfl
  | seg x i l t _ ih =>
    intro n h
    rw [Exp.size] at h
    cases inside : Nat.ble (i + l) 32 with
    | false => rw [inside] at h; cases h
    | true =>
      rw [inside, Bool.cond_true, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      have le := Nat.le_of_ble_eq_true inside
      rw [Exp.str_seg, List.length_append, ih hr, List.length_take, List.length_drop,
        U256.length_toBytes]
      omega
  | mem x k l t _ ih =>
    intro n h
    rw [Exp.size, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    rw [Exp.str_mem, List.length_append, ih hr, Memory.read_length]
  | _ => intro n h; cases h

private theorem take_drop_append {A B : Bytes} {i n : Nat} (inside : i ≤ A.length)
    (more : A.length - i ≤ n) :
    ((A ++ B).drop i).take n = A.drop i ++ (B.drop 0).take (n - (A.length - i)) := by
  rw [List.drop_append_of_le_length inside, List.take_append, List.length_drop, List.drop_zero,
    List.take_of_length_le (by rw [List.length_drop]; exact more)]

private theorem drop_append_ge {A B : Bytes} {i n : Nat} (past : A.length ≤ i) :
    ((A ++ B).drop i).take n = (B.drop (i - A.length)).take n := by
  rw [List.drop_append, List.drop_of_length_le past, List.nil_append]

private theorem read_drop_take (m : Memory) (a l i n : Nat) (inside : i + n ≤ l) :
    ((m.read a l).1.drop i).take n = (m.read (a + i) n).1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le inside
  rw [Memory.read_append, Memory.read_append, List.append_assoc,
    List.drop_append_of_le_length (by rw [Memory.read_length]),
    List.drop_of_length_le (by rw [Memory.read_length]), List.nil_append,
    List.take_append_of_le_length (by rw [Memory.read_length]),
    List.take_of_length_le (by rw [Memory.read_length])]

theorem Exp.str_slice (ρ : Env) {s : Exp} : ∀ {l : Nat}, s.size = some l → ∀ (i n : Nat),
    (s.slice i n).str ρ = ((s.str ρ).drop i).take n := by
  induction s with
  | nil => intro l _ i n; simp only [Exp.slice, Exp.str_nil, List.drop_nil, List.take_nil]
  | seg x j l t _ ih =>
    intro m h i n
    have len : (((x.den ρ).toBytes.drop j).take l).length = l := by
      have whole := Exp.length_str ρ (s := .seg x j l .nil) (n := l) (by
        rw [Exp.size] at h ⊢
        cases inside : Nat.ble (j + l) 32 with
        | false => rw [inside] at h; cases h
        | true => rfl)
      rw [Exp.str_seg, Exp.str_nil, List.append_nil] at whole
      exact whole
    have rest : ∃ r, t.size = some r := by
      rw [Exp.size] at h
      cases inside : Nat.ble (j + l) 32 with
      | false => rw [inside] at h; cases h
      | true =>
        rw [inside, Bool.cond_true, Option.map_eq_some_iff] at h
        exact ⟨_, h.choose_spec.1⟩
    obtain ⟨r, hr⟩ := rest
    rw [Exp.slice, Exp.str_seg]
    cases none : Nat.beq n 0 with
    | true => rw [Nat.beq_eq] at none; subst none; rw [List.take_zero]; rfl
    | false =>
      cases past : Nat.ble l i with
      | true =>
        have past := Nat.le_of_ble_eq_true past
        rw [Bool.cond_false, Bool.cond_true, ih hr, drop_append_ge (by omega), len]
      | false =>
        have before : i < l := Nat.lt_of_not_le fun h => by
          rw [Nat.ble_eq_true_of_le h] at past; cases past
        cases short : Nat.ble n (l - i) with
        | true =>
          have short := Nat.le_of_ble_eq_true short
          rw [Bool.cond_false, Bool.cond_false, Bool.cond_true, Exp.str_seg, Exp.str_nil, List.append_nil,
            List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by rw [List.length_drop]; omega), List.drop_take,
            List.drop_drop, List.take_take, Nat.min_eq_left short]
        | false =>
          have long : l - i ≤ n := Nat.le_of_lt (Nat.lt_of_not_le fun h => by
            rw [Nat.ble_eq_true_of_le h] at short; cases short)
          rw [Bool.cond_false, Bool.cond_false, Bool.cond_false, Exp.str_seg, ih hr, take_drop_append (by omega)
            (by omega), len, List.drop_take, List.drop_drop]
  | mem x k l t _ ih =>
    intro m h i n
    have len := Memory.read_length ρ.memory ((x.den ρ).toNat + k) l
    rw [Exp.size, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, _⟩ := h
    rw [Exp.slice, Exp.str_mem]
    cases none : Nat.beq n 0 with
    | true => rw [Nat.beq_eq] at none; subst none; rw [List.take_zero]; rfl
    | false =>
      cases past : Nat.ble l i with
      | true =>
        have past := Nat.le_of_ble_eq_true past
        rw [Bool.cond_false, Bool.cond_true, ih hr, drop_append_ge (by omega), len]
      | false =>
        have before : i < l := Nat.lt_of_not_le fun h => by
          rw [Nat.ble_eq_true_of_le h] at past; cases past
        cases short : Nat.ble n (l - i) with
        | true =>
          have short := Nat.le_of_ble_eq_true short
          rw [Bool.cond_false, Bool.cond_false, Bool.cond_true, Exp.str_mem, Exp.str_nil, List.append_nil,
            List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by rw [List.length_drop]; omega),
            read_drop_take _ _ _ _ _ (by omega), Nat.add_assoc]
        | false =>
          have long : l - i ≤ n := Nat.le_of_lt (Nat.lt_of_not_le fun h => by
            rw [Nat.ble_eq_true_of_le h] at short; cases short)
          have tail := read_drop_take ρ.memory ((x.den ρ).toNat + k) l i (l - i) (by omega)
          rw [List.take_of_length_le (by rw [List.length_drop]; omega)] at tail
          rw [Bool.cond_false, Bool.cond_false, Bool.cond_false, Exp.str_mem, ih hr, take_drop_append (by omega)
            (by omega), len, tail, Nat.add_assoc]
  | _ => intro l h; cases h

/-! ## Writes -/

/-- `len` bytes written at `base + off`. -/
structure Wr where
  base : Exp
  off : Nat
  len : Nat
  str : Exp

/-- The byte at `j` after the writes, newest first, to the memory of `ρ`. -/
def overlay (ρ : Env) : List Wr → Nat → UInt8
  | [], j => ρ.memory.byteAt j
  | w :: ws, j =>
    if (w.base.den ρ).toNat + w.off ≤ j ∧ j < (w.base.den ρ).toNat + w.off + w.len then
      (w.str.str ρ).getD (j - ((w.base.den ρ).toNat + w.off)) 0
    else overlay ρ ws j

/-- The bytes of a range after the writes. -/
def range (ρ : Env) (ws : List Wr) (i n : Nat) : Bytes :=
  (List.range n).map fun k => overlay ρ ws (i + k)

/-- Every write is as long as it says. -/
def Wr.ok (w : Wr) : Bool :=
  match w.str.size with
  | some n => Nat.beq n w.len
  | none => false

/-- `n` bytes at `b + k`, as a string. A range that a write to the same base cuts is read in three
parts; a write to another base must be known to lie apart. -/
def fetch (F : Facts) : List Wr → Exp → Nat → Nat → Option Exp
  | [], b, k, n => some (bif Nat.beq n 0 then .nil else .mem b k n .nil)
  | w :: ws, b, k, n =>
    bif Nat.beq n 0 then some .nil
    else bif w.base.beq b then
      bif Nat.ble (k + n) w.off || Nat.ble (w.off + w.len) k then fetch F ws b k n
      else match fetch F ws b k (w.off - k),
          fetch F ws b (w.off + w.len) (k + n - (w.off + w.len)) with
        | some s, some u =>
          some (s.app ((w.str.slice (k - w.off) (min (k + n) (w.off + w.len) - max k w.off)).app u))
        | _, _ => none
    else bif F.below depth b (k + n) w.base w.off || F.below depth w.base (w.off + w.len) b k then
      fetch F ws b k n
    else none

private theorem range_append (ρ : Env) (ws : List Wr) (i a b : Nat) :
    range ρ ws i (a + b) = range ρ ws i a ++ range ρ ws (i + a) b := by
  simp only [range, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, Nat.add_assoc]

private theorem range_apart {ρ : Env} {w : Wr} {ws : List Wr} {i n : Nat}
    (apart : n = 0 ∨ i + n ≤ (w.base.den ρ).toNat + w.off ∨
      (w.base.den ρ).toNat + w.off + w.len ≤ i) :
    range ρ (w :: ws) i n = range ρ ws i n := by
  apply List.map_congr_left
  intro k member
  rw [List.mem_range] at member
  rw [overlay, ite_eq_right (by omega)]

private theorem range_inside {ρ : Env} {w : Wr} {ws : List Wr} {i n : Nat}
    (len : (w.str.str ρ).length = w.len) (after : (w.base.den ρ).toNat + w.off ≤ i)
    (before : i + n ≤ (w.base.den ρ).toNat + w.off + w.len) :
    range ρ (w :: ws) i n =
      ((w.str.str ρ).drop (i - ((w.base.den ρ).toNat + w.off))).take n := by
  apply List.ext_getElem?
  intro k
  rw [range, List.getElem?_map]
  by_cases lt : k < n
  · rw [List.getElem?_range lt, Option.map_some, overlay, ite_eq_left (by omega),
      List.getElem?_take_of_lt lt, List.getElem?_drop,
      show i + k - ((w.base.den ρ).toNat + w.off) = i - ((w.base.den ρ).toNat + w.off) + k by omega,
      List.getElem?_eq_getElem (by omega), List.getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega), Option.map_none,
      List.getElem?_eq_none (by rw [List.length_take]; omega)]

theorem fetch_sound {F : Facts} {ρ : Env} (hold : F.Hold ρ) {ws : List Wr}
    (ok : ∀ w ∈ ws, w.ok = true) : ∀ {b : Exp} {k n : Nat} {s : Exp}, fetch F ws b k n = some s →
      s.str ρ = range ρ ws ((b.den ρ).toNat + k) n := by
  induction ws with
  | nil =>
    intro b k n s h
    simp only [fetch, Option.some.injEq] at h
    subst h
    cases none : Nat.beq n 0 with
    | true => rw [Nat.beq_eq] at none; subst none; rfl
    | false =>
      rw [Bool.cond_false, Exp.str_mem, Exp.str_nil, List.append_nil, Memory.read_eq_map]
      rfl
  | cons w ws ih =>
    intro b k n s h
    have ih := fun {b k n s} => @ih (fun w h => ok w (List.mem_cons_of_mem _ h)) b k n s
    obtain ⟨size, len⟩ : ∃ l, w.str.size = some l ∧ l = w.len := by
      have := ok w List.mem_cons_self
      rw [Wr.ok] at this
      split at this
      · rename_i l size; exact ⟨l, size, Nat.beq_eq ▸ this⟩
      · cases this
    obtain ⟨size, rfl⟩ := len
    have len := Exp.length_str ρ size
    rw [fetch] at h
    cases none : Nat.beq n 0 with
    | true =>
      rw [none] at h
      cases h
      rw [Nat.beq_eq] at none; subst none; rfl
    | false =>
      rw [none, Bool.cond_false] at h
      cases same : w.base.beq b with
      | true =>
        have same := Exp.eq_of_beq same
        rw [‹w.base.beq b = true›, Bool.cond_true] at h
        cases apart : (Nat.ble (k + n) w.off || Nat.ble (w.off + w.len) k) with
        | true =>
          rw [apart, Bool.cond_true] at h
          rw [Bool.or_eq_true] at apart
          rw [ih h, range_apart]
          rw [same]
          rcases apart with h | h <;> have := Nat.le_of_ble_eq_true h <;> omega
        | false =>
          rw [apart, Bool.cond_false] at h
          rw [Bool.or_eq_false_iff] at apart
          have left : w.off < k + n := Nat.lt_of_not_le fun h => by
            rw [Nat.ble_eq_true_of_le h] at apart; exact Bool.noConfusion apart.1
          have right : k < w.off + w.len := Nat.lt_of_not_le fun h => by
            rw [Nat.ble_eq_true_of_le h] at apart; exact Bool.noConfusion apart.2
          split at h
          · rename_i s u hs hu
            cases h
            rw [Exp.str_app, Exp.str_app, Exp.str_slice ρ size, ih hs, ih hu]
            generalize lo_eq : max k w.off = lo
            generalize hi_eq : min (k + n) (w.off + w.len) = hi
            have lo_is : lo = k + (w.off - k) := by omega
            have hi_is : hi = k + n ∧ k + n ≤ w.off + w.len ∨
                hi = w.off + w.len ∧ w.off + w.len ≤ k + n := by omega
            clear lo_eq hi_eq
            have parts : n = (w.off - k) + ((hi - lo) +
                (k + n - (w.off + w.len))) := by omega
            have first := range_apart (ρ := ρ) (w := w) (ws := ws) (i := (b.den ρ).toNat + k)
              (n := w.off - k) (by rw [same]; omega)
            have second := range_inside (ρ := ρ) (ws := ws) (i := (b.den ρ).toNat + k + (w.off - k))
              (n := hi - lo) len (by rw [same]; omega) (by rw [same]; omega)
            have third := range_apart (ρ := ρ) (w := w) (ws := ws) (n := k + n - (w.off + w.len))
              (i := (b.den ρ).toNat + k + (w.off - k) + (hi - lo)) (by rw [same]; omega)
            conv => rhs; rw [parts]
            rw [range_append, range_append, first, second, third, same]
            congr 2
            · congr 2; omega
            · by_cases more : k + n ≤ w.off + w.len
              · rw [show k + n - (w.off + w.len) = 0 by omega]; rfl
              · congr 1; omega
          · cases h
      | false =>
        rw [same, Bool.cond_false] at h
        cases apart : (F.below depth b (k + n) w.base w.off ||
            F.below depth w.base (w.off + w.len) b k) with
        | true =>
          rw [apart, Bool.cond_true] at h
          rw [Bool.or_eq_true] at apart
          rw [ih h, range_apart]
          rcases apart with h | h <;> have := Facts.below_sound hold h <;> omega
        | false => rw [apart] at h; cases h

/-- The word at `b + k`. -/
def Exp.joinS (s : Exp) : Exp :=
  match s with
  | .seg x 0 32 .nil => x
  | .mem x k 32 .nil => .word x k
  | s => .join s

theorem Exp.den_joinS (ρ : Env) (s : Exp) : s.joinS.den ρ = Bytes.toU256 (s.str ρ) := by
  unfold Exp.joinS
  split
  · rw [Exp.str_seg, Exp.str_nil, List.append_nil, List.drop_zero, List.take_of_length_le (Nat.le_refl 32),
      U256.toU256_toBytes]
  · rw [Exp.str_mem, Exp.str_nil, List.append_nil]; rfl
  · rfl

end Blanc.Lift.Sym
