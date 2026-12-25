import Blanc.NativePilot.Nitro.Proof.Walk
import Blanc.Nitro.Check.Reading
import Batteries.Data.Nat.Bitwise.Lemmas
import Jaune.WordBits

/-!
# The Merkle fold of the native verifier

`fold` climbs from a leaf to a root over the hashes that lie in the proof.
-/

namespace Blanc.NativePilot.Nitro

open Jaune Blanc.Lift Blanc.NativePilot.Compiler
open Blanc.Chain (asciiBytes)

variable {R : CallRule} {W : World} {ctx : CallContext} {S : List U256} {rd : Bytes} {k L : Nat}
  {Q : End → Trace → Prop} {m m' : Memory}

/-! ## What is computed -/

/-- What the node above `h` and `s` hashes after its tag. Bit 0 of the index `i` of `h` says which
one is on the right. -/
def children (i : Nat) (h s : U256) : Bytes :=
  if i % 2 = 0 then h.toBytes ++ s.toBytes else s.toBytes ++ h.toBytes

/-- The word that `fold` leaves, for a leaf `h` with the index `i` and the hashes of `path`. -/
def foldWord (tag : Bytes) : (i : Nat) → (h : U256) → (path : List U256) → U256
  | _, h, [] => h
  | i, h, s :: path => foldWord tag (i / 2) (tag ++ children i h s).keccak path

/-- The strings that `fold` hashes. -/
def foldActs (tag : Bytes) : (i : Nat) → (h : U256) → (path : List U256) → List Act
  | _, _, [] => []
  | i, h, s :: path =>
    .hash (tag ++ children i h s) :: foldActs tag (i / 2) (tag ++ children i h s).keccak path

theorem foldWord_cons (tag : Bytes) (i : Nat) (h s : U256) (path : List U256) :
    foldWord tag i h (s :: path) = foldWord tag (i / 2) (tag ++ children i h s).keccak path := by
  rw [foldWord]

theorem foldActs_cons (tag : Bytes) (i : Nat) (h s : U256) (path : List U256) :
    foldActs tag i h (s :: path) = .hash (tag ++ children i h s) ::
      foldActs tag (i / 2) (tag ++ children i h s).keccak path := by
  rw [foldActs]

/-- The `n` words of the call's input from the position `c` on. -/
def wordsAt (input : Bytes) : (c n : Nat) → List U256
  | _, 0 => []
  | c, n + 1 => Bytes.toU256 (input.sliceD c 32 0) :: wordsAt input (c + 32) n

private theorem wordsAt_succ (input : Bytes) (c n : Nat) : wordsAt input c (n + 1) =
    Bytes.toU256 (input.sliceD c 32 0) :: wordsAt input (c + 32) n := by
  rw [wordsAt]

/-- The number of hashes in the path at `p`: its first byte. -/
def countAt (input : Bytes) (p : Nat) : Nat :=
  ((Bytes.toU256 (input.sliceD p 32 0)).toBytes.getD 0 0).toNat

/-- `w` names a kind of tree, in ASCII with `z` zero bytes before it, at least 13, and `tag` starts
the strings of its nodes. -/
def Kind (w : U256) (z : Nat) (tag : Bytes) : Prop :=
  (13 ≤ z ∧ z ≤ 32) ∧ (U256.leadingZeros w).toU256 >>> 3 = Nat.toU256 z ∧
    w.toBytes.drop z ++ asciiBytes " merkle tree:" = tag

/-! ## The routine -/

private theorem branchBit {i : U256} {b : Nat} (bit : i.toNat % 2 = b) :
    U256.and (Nat.toU256 32) (i <<< (Nat.toU256 5).toNat) = Nat.toU256 (32 * b) := by
  subst bit
  apply U256.toNat_inj
  rw [U256.toNat_and, U256.toNat_shiftLeft, U256.toNat_toU256_of_lt (by decide),
    U256.toNat_toU256_of_lt (by decide), U256.toNat_toU256_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (32 : Nat) = 2 ^ 5 from rfl, Nat.testBit_and, Nat.testBit_two_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_two_pow_mul]
  by_cases h : 5 = j
  · subst h
    simp only [Nat.testBit_zero, Nat.sub_self, decide_true, Nat.le_refl, Bool.true_and,
      Nat.mod_mod, ge_iff_le]
    rfl
  · by_cases l : 5 ≤ j
    · have high : (i.toNat % 2).testBit (j - 5) = false := Nat.testBit_lt_two_pow <|
        Nat.lt_of_lt_of_le (Nat.mod_lt _ Nat.two_pos)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j - 5))
      simp only [h, decide_false, Bool.false_and, high, Bool.and_false]
    · simp only [h, l, decide_false, Bool.false_and]

private theorem half (i : U256) : (i >>> (Nat.toU256 1).toNat).toNat = i.toNat / 2 := by
  rw [U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

/-- The preimage of a node: the tag, that ends at 45, and the children in their order. -/
private theorem node_read {z : Nat} {x y : U256} {tag : Bytes} (le : z ≤ 32)
    (tagged : (m.read z (45 - z)).1 = tag) (kept : ∀ j, j < 45 → m'.byteAt j = m.byteAt j)
    (first : m'.wordAt 45 = x) (second : m'.wordAt 77 = y) :
    (m'.read z (109 - z)).1 = tag ++ (x.toBytes ++ y.toBytes) := by
  rw [show 109 - z = (45 - z) + (32 + 32) by omega, Memory.read_append, Memory.read_append,
    show z + (45 - z) = 45 by omega, ← first, ← second, Memory.read_wordAt_bytes,
    Memory.read_wordAt_bytes, ← tagged]
  exact congrArg (· ++ _) (Memory.read_eq_of_agreeOn fun j _ lt => kept j (by omega))

/-- The code after the hash of a step, which goes back to the test. -/
private abbrev next : SFunc := .next (.plain (.swap 5)) (.next (.plain .pop) Tree.«fold.test»)

private theorem next_toNat {c end_ : U256} {n : Nat} (far : end_.toNat = c.toNat + 32 * (n + 1)) :
    (c + Nat.toU256 32).toNat = c.toNat + 32 := by
  rw [U256.toNat_add, U256.toNat_toU256_of_lt (by decide), Nat.lowBits_eq]
  have := end_.toNat_lt
  omega

/-- One hash of the path. -/
private theorem fold_step (set : Setting ctx L) {ret z i h c end_ : U256} {tag : Bytes}
    (room : S.length + 40 ≤ 1024) (size : m.size ≤ L) (gas : 200 < k)
    (zle : 13 ≤ z.toNat ∧ z.toNat ≤ 32) (tagged : (m.read z.toNat (45 - z.toNat)).1 = tag)
    (rest : ∀ m', Above 109 L m m' →
      (m'.read z.toNat (45 - z.toNat)).1 = tag →
      SFunc.Ends R trees W ctx
        ⟨(tag ++ children i.toNat h (Bytes.toU256 (ctx.calldata.sliceD c.toNat 32 0))).keccak ::
          end_ :: (c + Nat.toU256 32) :: ret :: z :: (i >>> (Nat.toU256 1).toNat) :: h :: S, m', rd⟩
        next (k - 133) fun e H =>
          Q e (.hash (tag ++ children i.toNat h (Bytes.toU256 (ctx.calldata.sliceD c.toNat 32 0)))
            :: H)) :
    SFunc.Ends R trees W ctx ⟨end_ :: c :: ret :: z :: i :: h :: S, m, rd⟩ Tree.«fold.step» k Q := by
  have fixed := set.fixed
  have length : (Nat.toU256 109 - z).toNat = 109 - z.toNat := by
    rw [U256.toNat_sub, U256.toNat_toU256_of_lt (by decide), Nat.lowBits_eq]
    omega
  -- The hash and what follows it, once both children have their places.
  have hashed {m₁ : Memory} {x y : U256} (size : m₁.size ≤ L) (grown : m.size ≤ m₁.size)
      (kept : ∀ j, j < 45 ∨ 109 ≤ j → m₁.byteAt j = m.byteAt j) (first : m₁.wordAt 45 = x)
      (second : m₁.wordAt 77 = y) (nodes : x.toBytes ++ y.toBytes =
        children i.toNat h (Bytes.toU256 (ctx.calldata.sliceD c.toNat 32 0))) :
      SFunc.Ends R trees W ctx ⟨z :: (Nat.toU256 109 - z) :: end_ :: (c + Nat.toU256 32) :: ret ::
        z :: (i >>> (Nat.toU256 1).toNat) :: h :: S, m₁, rd⟩ (.next (.plain .keccak256) next)
        (k - 28 - 57) Q := by
    refine .keccak (n := 3) (by simp only [List.length_cons]; omega) set.words size
      (by rw [length]; omega) (by rw [length]; omega) fun m₂ size more bytes => ?_
    rw [length, node_read zle.2 tagged (fun j lt => kept j (.inl lt)) first second, nodes]
    exact .more (rest m₂ ⟨size, Nat.le_trans grown more, fun j le => (bytes j).trans (kept j (.inr le))⟩
      ((Memory.read_eq_of_agreeOn fun j _ lt =>
        (bytes j).trans (kept j (.inl (by omega)))).trans tagged)) (by omega)
  native_reach -[fold.step, ← fold.test]
  rcases Nat.mod_two_eq_zero_or_one i.toNat with bit | bit <;> rw [branchBit bit]
  · change SFunc.Ends _ _ _ _ ⟨Nat.toU256 45 :: h :: Nat.toU256 0 :: _, _, _⟩ _ _ _
    native_reach -[fold.step, ← fold.test]
    exact hashed size (Nat.le_trans ‹_› grown) (fun j out => (frame_1 j out).trans (frame j)) (by assumption) (by assumption)
      (ite_eq_left bit).symm
  · change SFunc.Ends _ _ _ _ ⟨Nat.toU256 77 :: h :: Nat.toU256 32 :: _, _, _⟩ _ _ _
    native_reach -[fold.step, ← fold.test]
    exact hashed size (Nat.le_trans ‹_› grown) (fun j out => (frame_1 j out).trans (frame j)) (by assumption) (by assumption)
      (ite_eq_right (by omega)).symm

/-- The rest of the path. -/
private theorem fold_loop (set : Setting ctx L) {ret z end_ : U256} {tag : Bytes}
    (room : S.length + 40 ≤ 1024) (zle : 13 ≤ z.toNat ∧ z.toNat ≤ 32) : ∀ {n : Nat} {i h c : U256}
    {m : Memory} {k : Nat} {Q : End → Trace → Prop}, m.size ≤ L →
    end_.toNat = c.toNat + 32 * (n + 1) → 161 * (n + 1) + 200 < k →
    (m.read z.toNat (45 - z.toNat)).1 = tag →
    (i.toNat / 2 ^ (n + 1) = 0 → ∀ m', Above 109 L m m' →
      SFunc.Ends R trees W ctx
        ⟨ret :: foldWord tag i.toNat h (wordsAt ctx.calldata c.toNat (n + 1)) :: end_ :: S, m', rd⟩
        Back.«fold.test» (k - (161 * (n + 1) + 45)) fun e H =>
          Q e (foldActs tag i.toNat h (wordsAt ctx.calldata c.toNat (n + 1)) ++ H)) →
    (i.toNat / 2 ^ (n + 1) ≠ 0 → ∀ H, Q .stuck H) →
    SFunc.Ends R trees W ctx ⟨end_ :: c :: ret :: z :: i :: h :: S, m, rd⟩ Tree.«fold.step» k Q := by
  intro n
  induction n with
  | zero =>
    intro i h c m k Q size far gas tagged good bad
    refine fold_step set room size (by omega) zle tagged fun m₁ above tagged => ?_
    have size := above.size
    simp only [Nat.zero_add, Nat.pow_one, wordsAt, foldWord, foldActs, List.cons_append, ← half]
      at good bad
    native_run -[fold.step, ← fold.test]
    · exact .more (good (congrArg U256.toNat h_1) _
        (above.trans ⟨size, grown, fun j _ => frame j⟩ (Nat.le_refl _))) (by omega)
    · exact bad (fun zero => h_1 (U256.toNat_inj _ _ zero)) _
    · refine (h_1 (xor_eq_zero.mpr (U256.toNat_inj _ _ ?_))).elim
      rw [next_toNat far]
      exact far
  | succ n ih =>
    intro i h c m k Q size far gas tagged good bad
    refine fold_step set room size (by omega) zle tagged fun m₁ above tagged => ?_
    have size := above.size
    have shift : (c + Nat.toU256 32).toNat = c.toNat + 32 := next_toNat far
    rw [wordsAt_succ, ← shift] at good
    simp only [Nat.pow_succ' (n := n + 1), ← Nat.div_div_eq_div_mul, foldWord_cons, foldActs_cons,
      List.cons_append, ← half] at good bad
    native_run -[fold.step, ← fold.test]
    any_goals
      have same := congrArg U256.toNat (xor_eq_zero.mp ‹end_.xor _ = 0›)
      omega
    have kept : Above 109 L m₁ m_1 := ⟨size, grown, fun j _ => frame j⟩
    refine ih size (by omega) (by omega)
      ((Memory.read_eq_of_agreeOn fun j _ _ => frame j).trans tagged)
      (fun short m₂ above' => ?_) fun long H => bad long _
    exact .more (good short m₂ (above.trans (kept.trans above'))) (by omega)

private theorem byte_word (b : UInt8) : b.toU256 = Nat.toU256 b.toNat :=
  U256.toNat_inj _ _ <| by
    rw [UInt8.toNat_toU256, U256.toNat_toU256_of_lt (Nat.lt_trans b.toNat_lt (by omega))]

private theorem end_word {p : U256} {n : Nat} (few : n < 256) (near : p.toNat < 2 ^ 200) :
    (Nat.toU256 n) <<< (Nat.toU256 5).toNat + p + Nat.toU256 1 = Nat.toU256 (p.toNat + 1 + 32 * n) := by
  apply U256.toNat_inj
  rw [U256.toNat_add, U256.toNat_add, U256.toNat_shiftLeft, U256.toNat_toU256_of_lt (by omega),
    U256.toNat_toU256_of_lt (by decide), U256.toNat_toU256_of_lt (by decide),
    U256.toNat_toU256_of_lt (by omega), Nat.shiftLeft_eq]
  simp only [Nat.lowBits_eq]
  omega

/-- **`fold` climbs to the root**, over the path at `p` that starts with its length, and goes back to
its caller with the root and the position after the path on the stack. `stop` is the end of the proof.
It rejects a path that does
not lie in the proof or that is too short for the index `i`. -/
theorem fold_ends (set : Setting ctx L) {ret w p i h stop : U256} {z : Nat} {tag : Bytes}
    (kind : Kind w z tag) (room : S.length + 40 ≤ 1024) (size : m.size ≤ L)
    (limit : m.wordAt 572 = stop)
    (near : p.toNat < 2 ^ 200) (gas : 161 * countAt ctx.calldata p.toNat + 400 < k)
    (good : p.toNat + 1 + 32 * countAt ctx.calldata p.toNat ≤ stop.toNat →
      i.toNat / 2 ^ countAt ctx.calldata p.toNat = 0 → ∀ m', Above 109 L m m' →
      SFunc.Ends R trees W ctx
        ⟨ret :: foldWord tag i.toNat h
            (wordsAt ctx.calldata (p.toNat + 1) (countAt ctx.calldata p.toNat)) ::
          Nat.toU256 (p.toNat + 1 + 32 * countAt ctx.calldata p.toNat) :: S, m', rd⟩
        Back.«fold.test» (k - (161 * countAt ctx.calldata p.toNat + 174)) fun e H =>
          Q e (foldActs tag i.toNat h
            (wordsAt ctx.calldata (p.toNat + 1) (countAt ctx.calldata p.toNat)) ++ H))
    (bad : ¬(p.toNat + 1 + 32 * countAt ctx.calldata p.toNat ≤ stop.toNat ∧
      i.toNat / 2 ^ countAt ctx.calldata p.toNat = 0) → ∀ H, Q .stuck H) :
    SFunc.Ends R trees W ctx ⟨ret :: w :: p :: i :: h :: S, m, rd⟩ Tree.«fold» k Q := by
  obtain ⟨zle, start, tagged⟩ := kind
  have few : countAt ctx.calldata p.toNat < 256 := UInt8.toNat_lt _
  have count : Sym.Bin.byte.den (Nat.toU256 0) (Bytes.toU256 (ctx.calldata.sliceD p.toNat 32 0)) =
    Nat.toU256 (countAt ctx.calldata p.toNat) := byte_word _
  generalize countAt ctx.calldata p.toNat = n at good bad gas few count
  have last := end_word few near
  rw [← count] at last
  have after : (p + Nat.toU256 1).toNat = p.toNat + 1 := by
    rw [U256.toNat_add, U256.toNat_toU256_of_lt (by decide), Nat.lowBits_eq]
    omega
  rw [← last] at good
  have tags {m₁ : Memory} (text : (m₁.read 0 45).1 = w.toBytes ++
      List.take 13 (List.drop 19 (Nat.toU256 2569157708366157840870780790074).toBytes)) :
      (m₁.read (Nat.toU256 z).toNat (45 - (Nat.toU256 z).toNat)).1 = tag := by
    rw [U256.toNat_toU256_of_lt (by omega)]
    have split := Memory.read_append m₁ 0 z (45 - z)
    rw [show z + (45 - z) = 45 by omega, Nat.zero_add, text] at split
    have := congrArg (List.drop z) split
    rw [List.drop_append_of_le_length (by exact zle.2),
      List.drop_left' (Memory.read_length ..)] at this
    rw [← this, ← tagged]
    have words : List.take 13 (List.drop 19 (Nat.toU256 2569157708366157840870780790074).toBytes) =
      asciiBytes " merkle tree:" := by decide +kernel
    rw [words]
  have start' : Nat.toU256 w.leadingZeros >>> (Nat.toU256 3).toNat = Nat.toU256 z := start
  native_run -[fold.step, ← fold.test]
  all_goals
    generalize Sym.Bin.byte.den _ _ <<< (_ : Nat) + p + Nat.toU256 1 = end_ at *
    have far : end_.toNat = p.toNat + 1 + 32 * n := by
      rw [last]
      exact U256.toNat_toU256_of_lt (by omega)
  · have empty : p.toNat + 1 + 32 * n = p.toNat + 1 := by
      rw [← far, ← after]
      exact congrArg U256.toNat (xor_eq_zero.mp ‹_›)
    obtain rfl : n = 0 := by omega
    obtain rfl := ‹i = 0›
    exact .more (good (far ▸ ‹_›) rfl _ ⟨size, grown, fun j le => frame j (.inr (by omega))⟩) (by omega)
  · refine bad (fun both => ‹i ≠ 0› (U256.toNat_inj _ _ ?_)) _
    have empty : p.toNat + 1 + 32 * n = p.toNat + 1 := by
      rw [← far, ← after]
      exact congrArg U256.toNat (xor_eq_zero.mp ‹_›)
    obtain rfl : n = 0 := by omega
    exact (Nat.div_one _).symm.trans both.2
  · obtain _ | n := n
    · refine (h_1 (xor_eq_zero.mpr (U256.toNat_inj _ _ ?_))).elim
      rw [far, after]
    · rw [start']
      refine fold_loop set room (by rw [U256.toNat_toU256_of_lt (by omega)]; exact zle) size
        (by rw [far, after]) (by omega) (tags text) (fun short m₂ above => ?_)
        fun long H => bad (fun both => long both.2) _
      have kept : Above 109 L m m_1 := ⟨size, grown, fun j le => frame j (.inr (by omega))⟩
      rw [after]
      exact .more (good (far ▸ ‹_›) short m₂ (kept.trans above)) (by omega)
  · exact bad (fun both => by omega) _

end Blanc.NativePilot.Nitro
