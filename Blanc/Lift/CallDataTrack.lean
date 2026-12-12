import Blanc.Lift.FreePtr.Run

/-! # Symbolic operands for call-data preparation

A word is unknown, constant, relative to the current free pointer, or read from the executing
account's storage. The domain retains just the operations needed to connect an EVM call's input
offset and size to its preceding memory writes. Stack descriptions cover the indexed words they
can name and make no claim about stack length.
-/

namespace Blanc.Lift.CallDataTrack

open Jaune Blanc.Lift.FreePtr Blanc.Lift.WordBits

/-- The mask used when a storage word is read as an address. -/
def addressMask : U256 := (2 ^ 160 - 1 : Nat).toU256

/-- Operands used to recognize writes to the selector and address argument of a call. -/
inductive Value where
  | unknown
  | constant (word : U256)
  | relative (offset : U256)
  | above (offset upper : Nat)
  | slot (key : U256)
  | addressSlot (key : U256)
deriving DecidableEq

def Value.Matches (fp : U256) (storage : Storage) : Value → U256 → Prop
  | .unknown, _ => True
  | .constant w, x => x = w
  | .relative k, x => FpGood fp ∧ x = fp + k
  | .above k cap, x => FpGood fp ∧ fp.toNat + k ≤ x.toNat ∧ x.toNat ≤ cap
  | .slot k, x => x = storage.get k
  | .addressSlot k, x => x = storage.get k &&& addressMask

private def addAbove (k cap : Nat) (w : U256) : Value :=
  if cap + w.toNat < 2 ^ 256 then .above (k + w.toNat) (cap + w.toNat) else .unknown

def Value.add : Value → Value → Value
  | .constant a, .constant b => .constant (a + b)
  | .relative a, .constant b => .relative (a + b)
  | .constant a, .relative b => .relative (a + b)
  | .above k cap, .constant a | .constant a, .above k cap =>
    addAbove k cap a
  | _, _ => .unknown

def Value.sub : Value → Value → Value
  | .constant a, .constant b => .constant (a - b)
  | .relative a, .constant b => .relative (a - b)
  | .relative a, .relative b => .constant (a - b)
  | _, _ => .unknown

def Value.and : Value → Value → Value
  | .constant a, .constant b => .constant (a &&& b)
  | .constant a, .slot k | .slot k, .constant a =>
    if a = addressMask then .addressSlot k else .unknown
  | _, _ => .unknown

def Value.constants (f : U256 → U256 → U256) : Value → Value → Value
  | .constant a, .constant b => .constant (f a b)
  | _, _ => .unknown

private theorem addAbove_sound {fp a b : U256} {s : Storage} {k cap : Nat} {w : U256}
    (ha : (Value.above k cap).Matches fp s a) (hb : b = w) :
    (addAbove k cap w).Matches fp s (a + b) := by
  unfold addAbove
  by_cases h : cap + w.toNat < 2 ^ 256
  · rw [ite_eq_left h]
    have ha' := ha.2.2
    have hab : a.toNat + b.toNat < 2 ^ 256 := by rw [hb]; omega
    change FpGood fp ∧ fp.toNat + (k + w.toNat) ≤ (a + b).toNat ∧
      (a + b).toNat ≤ cap + w.toNat
    rw [U256.toNat_add_eq_of_add_no_overflow _ _ hab, hb]
    exact ⟨ha.1, by have := ha.2.1; omega, by omega⟩
  · rw [ite_eq_right h]; trivial

theorem Value.add_sound {fp a b : U256} {s : Storage} {x y : Value}
    (hx : x.Matches fp s a) (hy : y.Matches fp s b) :
    (x.add y).Matches fp s (a + b) := by
  unfold Value.add
  split <;> simp only [Value.Matches] at hx hy ⊢
  · rw [hx, hy]
  · exact ⟨hx.1, by rw [hx.2, hy, U256.add_assoc]⟩
  · rename_i c d
    exact ⟨hy.1, by rw [hx, hy.2, ← U256.add_assoc, U256.add_comm (xs := c) (ys := fp), U256.add_assoc]⟩
  · exact addAbove_sound hx hy
  · rw [U256.add_comm (xs := a) (ys := b)]
    exact addAbove_sound hy hx

private theorem relative_sub (p a b : U256) : p + a - (p + b) = a - b := by
  apply U256.eq_of_encode
  simp only [WordRepresentation.encode_sub, WordRepresentation.encode_add]
  generalize WordRepresentation.encode p = P
  generalize WordRepresentation.encode a = A
  generalize WordRepresentation.encode b = B
  rw [BitVec.sub_eq_add_neg (P + A), BitVec.neg_add, BitVec.sub_eq_add_neg (-P),
    BitVec.add_comm P A, ← BitVec.add_assoc (A + P), ← BitVec.sub_eq_add_neg (A + P),
    BitVec.add_sub_cancel, BitVec.sub_eq_add_neg A]

private theorem relative_sub_constant (p a b : U256) : p + a - b = p + (a - b) := by
  apply U256.eq_of_encode
  simp only [WordRepresentation.encode_sub, WordRepresentation.encode_add]
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg (WordRepresentation.encode a),
    BitVec.add_assoc]

theorem Value.sub_sound {fp a b : U256} {s : Storage} {x y : Value}
    (hx : x.Matches fp s a) (hy : y.Matches fp s b) :
    (x.sub y).Matches fp s (a - b) := by
  unfold Value.sub
  split <;> simp only [Value.Matches] at hx hy ⊢
  · rw [hx, hy]
  · exact ⟨hx.1, by rw [hx.2, hy, relative_sub_constant]⟩
  · rw [hx.2, hy.2, relative_sub]

theorem Value.and_sound {fp a b : U256} {s : Storage} {x y : Value}
    (hx : x.Matches fp s a) (hy : y.Matches fp s b) :
    (x.and y).Matches fp s (a &&& b) := by
  unfold Value.and
  split
  · simp only [Value.Matches] at hx hy ⊢
    rw [hx, hy]
  · split
    · rename_i hmask
      simp only [Value.Matches] at hx hy ⊢
      rw [hx, hy, hmask, U256.and_comm]
    · trivial
  · split
    · rename_i hmask
      simp only [Value.Matches] at hx hy ⊢
      rw [hx, hy, hmask]
    · trivial
  · trivial

theorem Value.constants_sound (f : U256 → U256 → U256)
    {fp a b : U256} {s : Storage} {x y : Value}
    (hx : x.Matches fp s a) (hy : y.Matches fp s b) :
    (Value.constants f x y).Matches fp s (f a b) := by
  unfold Value.constants
  split
  · simp only [Value.Matches] at hx hy ⊢
    rw [hx, hy]
  · trivial

theorem Value.relative_toNat {fp k x : U256} {s : Storage} (h : (Value.relative k).Matches fp s x)
    (hk : k.toNat < 2 ^ 32) : x.toNat = fp.toNat + k.toNat := by
  obtain ⟨⟨_, hfp⟩, rfl⟩ := h
  rw [toNat_add_lt]
  apply Nat.mod_eq_of_lt
  unfold fpCap at hfp
  omega

/-- An entry annotation may forget a value or widen a range of addresses. -/
def Value.le (a b : Value) : Bool :=
  decide (a = b ∨ b = .unknown) ||
    match a, b with
    | .relative k, .above lo hi =>
      decide (lo ≤ k.toNat ∧ fpCap + k.toNat ≤ hi ∧ k.toNat < 2 ^ 32)
    | .above lo hi, .above lo' hi' => decide (lo' ≤ lo ∧ hi ≤ hi')
    | _, _ => false

theorem Value.le_sound {a b : Value} {fp v : U256} {s : Storage}
    (h : a.le b = true) (hm : a.Matches fp s v) : b.Matches fp s v := by
  unfold Value.le at h
  rcases Bool.or_eq_true_iff.mp h with heq | ht
  · rcases of_decide_eq_true heq with rfl | rfl
    · exact hm
    · trivial
  · split at ht
    · obtain ⟨hlo, hhi, hk⟩ := of_decide_eq_true ht
      have hv := relative_toNat hm hk
      have hp := hm.1
      exact ⟨hp, by omega, by have := hp.2; omega⟩
    · obtain ⟨hlo, hhi⟩ := of_decide_eq_true ht
      exact ⟨hm.1, by have := hm.2.1; omega, by have := hm.2.2; omega⟩
    · cases ht

/-- Read a symbolic stack word, supplying the unconstrained word below its described prefix. -/
def atWord (xs : List Value) (i : Nat) : Value := xs[i]?.getD .unknown

/-- Set a symbolic stack word, extending the prefix with unknowns as necessary. -/
def setWord : List Value → Nat → Value → List Value
  | [], 0, v => [v]
  | _ :: xs, 0, v => v :: xs
  | [], i + 1, v => .unknown :: setWord [] i v
  | x :: xs, i + 1, v => x :: setWord xs i v

def StackMatches (fp : U256) (s : Storage) (abstract : List Value) (actual : List U256) : Prop :=
  ∀ i w, actual[i]? = some w → (atWord abstract i).Matches fp s w

theorem StackMatches.empty (fp : U256) (s : Storage) (actual : List U256) :
    StackMatches fp s [] actual := fun _ _ _ => trivial

theorem StackMatches.cons {fp w : U256} {s : Storage} {x : Value} {xs : List Value}
    {ws : List U256} (hx : x.Matches fp s w) (hm : StackMatches fp s xs ws) :
    StackMatches fp s (x :: xs) (w :: ws) := by
  intro i v hv
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
    subst v
    exact hx
  | succ i => exact hm i v hv

theorem StackMatches.drop {fp : U256} {s : Storage} {xs : List Value} {ws : List U256}
    (hm : StackMatches fp s xs ws) (n : Nat) :
    StackMatches fp s (xs.drop n) (ws.drop n) := by
  intro i v hv
  simp only [atWord, List.getElem?_drop] at hv ⊢
  exact hm (n + i) v hv

private theorem atWord_setWord_self (xs : List Value) (i : Nat) (x : Value) :
    atWord (setWord xs i x) i = x := by
  induction i generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih =>
    cases xs with
    | nil => exact ih []
    | cons y ys => exact ih ys

private theorem atWord_setWord_ne (xs : List Value) (i j : Nat) (x : Value) (h : j ≠ i) :
    atWord (setWord xs i x) j = atWord xs j := by
  induction i generalizing xs j with
  | zero => cases j with
    | zero => exact (h rfl).elim
    | succ j => cases xs <;> rfl
  | succ i ih =>
    cases j with
    | zero => cases xs <;> rfl
    | succ j =>
      have hj : j ≠ i := fun he => h (congrArg Nat.succ he)
      cases xs with
      | nil => exact ih [] j hj
      | cons y ys => exact ih ys j hj

theorem StackMatches.set {fp w : U256} {s : Storage} {xs : List Value} {ws : List U256}
    {x : Value} (hm : StackMatches fp s xs ws) (hx : x.Matches fp s w) (i : Nat) :
    StackMatches fp s (setWord xs i x) (ws.set i w) := by
  intro j v hv
  by_cases hj : j = i
  · subst j
    rw [atWord_setWord_self]
    rw [List.getElem?_set_self'] at hv
    cases hget : ws[i]? with
    | none => rw [hget] at hv; cases hv
    | some _ =>
      rw [hget] at hv
      cases hv
      exact hx
  · rw [atWord_setWord_ne _ _ _ _ hj]
    rw [List.getElem?_set_ne (Ne.symm hj)] at hv
    exact hm j v hv

theorem StackMatches.set_same {fp w : U256} {s : Storage} {xs : List Value} {ws : List U256}
    {x : Value} (hm : StackMatches fp s xs ws) (hx : x.Matches fp s w) {i : Nat}
    (hi : ws[i]? = some w) : StackMatches fp s (setWord xs i x) ws := by
  have h := hm.set hx i
  have hlt := List.getElem?_eq_some_iff.mp hi |>.1
  have heq : ws[i] = w := by
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hi
    exact hi
  rwa [← heq, List.set_getElem_self hlt] at h

/-- Check every described word of the destination stack. -/
def stackLe (a b : List Value) : Bool :=
  (List.range b.length).all fun i => (atWord a i).le (atWord b i)

theorem StackMatches.weaken {fp : U256} {s : Storage} {a b : List Value}
    {ws : List U256} (h : stackLe a b = true) (hm : StackMatches fp s a ws) :
    StackMatches fp s b ws := by
  intro i w hw
  by_cases hi : i < b.length
  · exact Value.le_sound (List.all_eq_true.mp h i (List.mem_range.mpr hi)) (hm i w hw)
  · unfold atWord
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    trivial

end Blanc.Lift.CallDataTrack
