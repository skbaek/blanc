import Jaune

/-! # Big-endian numbers in fixed windows

Reading a window of bytes as a natural number, and writing a number back into
a 32-byte window. `Bytes.sliceToNat` on a window holding a whole word is that
word, and a number below `2 ^ 256` packed to 32 bytes is its word's encoding. -/

namespace Blanc.Chain

open Jaune

theorem toNat_append (a b : Bytes) :
    Bytes.toNat (a ++ b) = Bytes.toNat a * 256 ^ b.length + Bytes.toNat b := by
  induction a with
  | nil =>
    change Bytes.toNat b = 0 * 256 ^ b.length + Bytes.toNat b
    omega
  | cons x a ih =>
    rw [List.cons_append, Bytes.toNat_cons, Bytes.toNat_cons, ih, List.length_append, Nat.pow_add,
      Nat.add_mul, Nat.mul_assoc]
    omega

theorem toNat_replicate_zero (n : Nat) : Bytes.toNat (List.replicate n (0 : UInt8)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Bytes.toNat_cons, ih]
    change 0 * _ + 0 = 0
    omega

/-- Byte strings of one length are equal when they denote the same number. -/
theorem eq_of_toNat_eq : ∀ {a b : Bytes}, a.length = b.length → Bytes.toNat a = Bytes.toNat b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, len, _ => by cases len
  | _ :: _, [], len, _ => by cases len
  | x :: a, y :: b, len, same => by
    have len' : a.length = b.length := Nat.succ.inj len
    rw [Bytes.toNat_cons, Bytes.toNat_cons, ← len'] at same
    have ha := Bytes.toNat_lt a
    have hb := Bytes.toNat_lt b
    rw [← len'] at hb
    have pos : 0 < 256 ^ a.length := Nat.pow_pos (by decide)
    have top : x.toNat = y.toNat := by
      have q := congrArg (· / 256 ^ a.length) same
      rwa [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt ha, Nat.add_comm (_ * _),
        Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hb, Nat.zero_add, Nat.zero_add] at q
    rw [top] at same
    rw [UInt8.toNat_inj.mp top, eq_of_toNat_eq len' (Nat.add_left_cancel same)]

/-- A byte string whose bytes are the base-256 digits of `v` denotes `v`. -/
theorem toNat_of_digits : ∀ (bs : Bytes) (v : Nat), v < 256 ^ bs.length →
    (∀ i < bs.length, (bs.getD i 0).toNat = v / 256 ^ (bs.length - 1 - i) % 256) →
    Bytes.toNat bs = v
  | [], v, small, _ => by
    change v < 1 at small
    change 0 = v
    omega
  | x :: bs, v, small, digits => by
    have pos : 0 < 256 ^ bs.length := Nat.pow_pos (by decide)
    have head : x.toNat = v / 256 ^ bs.length := by
      have h := digits 0 (Nat.succ_pos _)
      change x.toNat = v / 256 ^ (bs.length + 1 - 1 - 0) % 256 at h
      rw [h, Nat.add_sub_cancel, Nat.sub_zero, Nat.mod_eq_of_lt]
      rw [List.length_cons, Nat.pow_succ] at small
      exact Nat.div_lt_of_lt_mul small
    have tail := toNat_of_digits bs (v % 256 ^ bs.length) (Nat.mod_lt _ pos) fun i hi => by
      have h := digits (i + 1) (Nat.succ_lt_succ hi)
      change (bs.getD i 0).toNat = v / 256 ^ (bs.length + 1 - 1 - (i + 1)) % 256 at h
      rw [h, show bs.length + 1 - 1 - (i + 1) = bs.length - 1 - i by omega]
      have split : 256 ^ bs.length = 256 ^ (bs.length - 1 - i) * 256 ^ (i + 1) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      rw [split, Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (Dvd.intro_left (256 ^ i) (Nat.pow_succ ..).symm)]
    rw [Bytes.toNat_cons, tail, head, Nat.mul_comm]
    exact Nat.div_add_mod v _

/-- The 32-byte encoding of a word denotes the word. -/
theorem toNat_toBytes (x : U256) : Bytes.toNat x.toBytes = x.toNat := by
  apply toNat_of_digits
  · rw [U256.length_toBytes, show (256 : Nat) ^ 32 = 2 ^ 256 by decide]
    exact U256.toNat_lt x
  · intro i hi
    rw [U256.length_toBytes] at hi ⊢
    rw [U256.toNat_getD_toBytes, ite_eq_left hi, Nat.shiftRight_eq_div_pow,
      show 248 - 8 * i = 8 * (32 - 1 - i) by omega, Nat.pow_mul]

theorem toBytes_length_le : ∀ (k n : Nat), n < 256 ^ k → (Nat.toBytes n).length ≤ k
  | k, 0, _ => by
    rw [show Nat.toBytes 0 = [] by simp only [Nat.toBytes, Nat.toBytes.go]]
    exact Nat.zero_le _
  | 0, n + 1, h => by
    change n + 1 < 1 at h
    omega
  | k + 1, n + 1, h => by
    rw [Nat.toBytes_length_succ]
    have := toBytes_length_le k ((n + 1) / 256) (Nat.div_lt_of_lt_mul (by
      rw [Nat.pow_succ, Nat.mul_comm] at h
      exact h))
    omega

private theorem takeD_of_length_le : ∀ (n : Nat) (bs : Bytes), bs.length ≤ n →
    bs.takeD n 0 = bs ++ List.replicate (n - bs.length) 0
  | 0, [], _ => rfl
  | 0, _ :: _, h => by cases h
  | n + 1, [], _ => congrArg (0 :: ·) (takeD_of_length_le n [] (Nat.zero_le _))
  | n + 1, x :: bs, h => by
    rw [List.length_cons, Nat.add_sub_add_right]
    exact congrArg (x :: ·) (takeD_of_length_le n bs (Nat.le_of_succ_le_succ h))

theorem pack_of_length_le {bs : Bytes} {n : Nat} (h : bs.length ≤ n) :
    Bytes.pack bs n = List.replicate (n - bs.length) 0 ++ bs := by
  unfold Bytes.pack List.takeRightD
  rw [takeD_of_length_le n _ (by rwa [List.length_reverse]), List.reverse_append, List.reverse_reverse,
    List.reverse_replicate, List.length_reverse]

/-- A number below `2 ^ 256` packed into 32 bytes is its word's encoding. -/
theorem pack_toBytes_word {n : Nat} (h : n < 2 ^ 256) :
    Bytes.pack (Nat.toBytes n) 32 = n.toU256.toBytes := by
  have short : (Nat.toBytes n).length ≤ 32 :=
    toBytes_length_le 32 n (by rwa [show (256 : Nat) ^ 32 = 2 ^ 256 by decide])
  rw [pack_of_length_le short]
  apply eq_of_toNat_eq
  · rw [List.length_append, List.length_replicate, U256.length_toBytes]
    omega
  · rw [toNat_append, toNat_replicate_zero, Bytes.toNat_toBytes, toNat_toBytes,
      U256.toNat_toU256_of_lt h]
    omega

/-- Reading a window the bytes fill: no zero padding takes part. -/
theorem sliceToNat_window (before window after : Bytes) {start size : Nat}
    (hs : before.length = start) (hn : window.length = size) :
    Bytes.sliceToNat (before ++ window ++ after) start size = Bytes.toNat window := by
  subst hs hn
  unfold Bytes.sliceToNat
  rw [List.append_assoc, List.drop_left]
  cases window with
  | nil =>
    cases after with
    | nil => rfl
    | cons x after => rfl
  | cons x window =>
    dsimp only [List.cons_append]
    rw [ite_eq_right (by
      rw [List.length_cons, List.length_cons, List.length_append]
      omega), ← List.cons_append, List.take_left]

/-- Reading a window that holds one encoded word. -/
theorem sliceToNat_word (before after : Bytes) (x : U256) {start : Nat} (hs : before.length = start) :
    Bytes.sliceToNat (before ++ x.toBytes ++ after) start 32 = x.toNat := by
  rw [sliceToNat_window before x.toBytes after hs (U256.length_toBytes x), toNat_toBytes]

end Blanc.Chain
