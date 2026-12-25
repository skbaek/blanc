import Blanc.Lift.SymSound

/-!
# `sym_run`

`sym_run` moves an evaluation goal `SFunc.Ends R fs W ctx ⟨S, m, rd⟩ f k Q` over straight code and
branches. It reads what it may use off the local context:

* `m.size ≤ L`, with `32 ∣ L` and `L < 2 ^ 256`: the bound on the memory (needed);
* `x.toNat + c ≤ y.toNat` and `x.toNat + c ≤ L`: where heap objects lie;
* `m.wordAt (x.toNat + c) = v` and `m.wordAt c = v`: words that are known;
* `T.length + r ≤ 1024`: the room above the unnamed rest `T` of the stack.

It leaves one goal for each place where the walk stops, with the new memory `m'`, its size, every
word known of it (`m'.wordAt (x.toNat + c) = v`) and its frame: outside the ranges written, `m'` is
`m`. A goal after a branch has the condition as a hypothesis.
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

/-- A word that is known at the start, as a write that changes nothing. -/
def cell (x : Exp) (k : Nat) (v : Exp) : Wr := ⟨x, k, 32, .seg v 0 32 .nil⟩

theorem shows_nil (size : ρ.memory.size ≤ ρ.limit) : Shows ρ [] ρ.memory := ⟨fun _ => rfl, size⟩

theorem ok_nil : ∀ w ∈ ([] : List Wr), w.ok = true := fun _ h => (List.not_mem_nil h).elim

theorem ok_cell {x v : Exp} {k : Nat} {ws : List Wr} (h : ∀ w ∈ ws, w.ok = true) :
    ∀ w ∈ cell x k v :: ws, w.ok = true := List.forall_mem_cons.mpr ⟨rfl, h⟩

theorem shows_cell {x v : Exp} {k : Nat} {ws : List Wr}
    (h : m.wordAt ((x.den ρ).toNat + k) = v.den ρ) (shows : Shows ρ ws m) :
    Shows ρ (cell x k v :: ws) m := by
  refine ⟨fun j => ?_, shows.size⟩
  rw [overlay]
  split
  · rename_i inside
    have str : (cell x k v).str.str ρ = (m.read ((x.den ρ).toNat + k) 32).1 := by
      rw [cell, Exp.str_seg, Exp.str_nil, List.append_nil, List.drop_zero,
        List.take_of_length_le (Nat.le_refl 32), ← h, Memory.read_wordAt_bytes]
    have inside : (x.den ρ).toNat + k ≤ j ∧ j < (x.den ρ).toNat + k + 32 := inside
    rw [str, Memory.read_eq_map, List.getD, List.getElem?_map]
    change _ = ((Option.map _ (List.range 32)[j - ((x.den ρ).toNat + k)]?).getD 0)
    rw [List.getElem?_range (by omega), Option.map_some, Option.getD_some]
    congr 1
    omega
  · exact shows.bytes j

theorem shows_const {v : Exp} {k : Nat} {ws : List Wr} (h : m.wordAt k = v.den ρ)
    (shows : Shows ρ ws m) : Shows ρ (cell (.lit 0) k v :: ws) m := by
  refine shows_cell ?_ shows
  have : ((Exp.lit 0).den ρ).toNat = 0 := by rw [Exp.den]; rfl
  rw [this, Nat.zero_add]
  exact h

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

/-- The ranges cover the first `n` writes. -/
def covers (hull : List (Exp × Nat × Nat)) : Nat → List Wr → Bool
  | n + 1, w :: ws => (hull.any fun r => r.1.beq w.base &&
      (Nat.ble r.2.1 w.off && Nat.ble (w.off + w.len) r.2.2)) && covers hull n ws
  | _, _ => true

/-- `j` lies in none of the ranges. -/
def Outside (ρ : Env) (j : Nat) : List (Exp × Nat × Nat) → Prop
  | [] => True
  | r :: rs => (j < (r.1.den ρ).toNat + r.2.1 ∨ (r.1.den ρ).toNat + r.2.2 ≤ j) ∧ Outside ρ j rs

private theorem Outside.apart {j : Nat} {hull : List (Exp × Nat × Nat)} (out : Outside ρ j hull) :
    ∀ r ∈ hull, j < (r.1.den ρ).toNat + r.2.1 ∨ (r.1.den ρ).toNat + r.2.2 ≤ j := by
  induction hull with
  | nil => intro r h; exact (List.not_mem_nil h).elim
  | cons r rs ih => exact List.forall_mem_cons.mpr ⟨out.1, ih out.2⟩

theorem overlay_outside {hull : List (Exp × Nat × Nat)} {j : Nat} (out : Outside ρ j hull)
    {old : List Wr} : ∀ {new : List Wr}, covers hull new.length (new ++ old) = true →
      overlay ρ (new ++ old) j = overlay ρ old j
  | [], _ => rfl
  | w :: ws, h => by
    rw [List.length_cons, List.cons_append, covers, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨r, member, h⟩, rest⟩ := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    have base := Exp.eq_of_beq h.1
    have low := Nat.le_of_ble_eq_true h.2.1
    have high := Nat.le_of_ble_eq_true h.2.2
    have apart := out.apart r member
    rw [base] at apart
    rw [List.cons_append, overlay, ite_eq_right (by omega)]
    exact overlay_outside out rest

/-- What the block did not write is as it was. -/
theorem Shows.frame {m' : Memory} {new old : List Wr} (after : Shows ρ (new ++ old) m')
    (before : Shows ρ old m) (hull : List (Exp × Nat × Nat))
    (h : covers hull new.length (new ++ old) = true) :
    ∀ j, Outside ρ j hull → m'.byteAt j = m.byteAt j := fun j out =>
  (after.bytes j).trans ((overlay_outside out h).trans (before.bytes j).symm)

end Blanc.Lift.Sym
