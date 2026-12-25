import Blanc.NativePilot.Nitro.Proof.Basic
import Blanc.Nitro.Check.Reading

/-!
# The Merkle fold of the native verifier

`fold` climbs from a leaf to a root over the hashes that lie in the proof.
-/

namespace Blanc.NativePilot.Nitro

open Jaune Blanc.Lift Blanc.NativePilot.Compiler
open Blanc.Chain (asciiBytes)

variable {R : CallRule} {W : World} {ctx : CallContext} {S : List U256} {data : Bytes}
  {e : End} {k : Nat} {H : List Act}

/-- What the node above `h` and `s` hashes after its tag. Bit 0 of the index `i` of `h` says which
one is on the right. -/
def children (i : Nat) (h s : U256) : Bytes :=
  if i % 2 = 0 then h.toBytes ++ s.toBytes else s.toBytes ++ h.toBytes

private theorem branchBit {i : Nat} (small : i < 2 ^ 256) :
    U256.and (Nat.toU256 32) (Nat.toU256 i <<< 5) = Nat.toU256 (32 * (i % 2)) := by
  apply U256.toNat_inj
  rw [U256.toNat_and, U256.toNat_shiftLeft, U256.toNat_toU256_of_lt small,
    U256.toNat_toU256_of_lt (by omega), U256.toNat_toU256_of_lt (by omega)]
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
    · have high : (i % 2).testBit (j - 5) = false := Nat.testBit_lt_two_pow <|
        Nat.lt_of_lt_of_le (Nat.mod_lt i Nat.two_pos)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j - 5))
      simp only [h, decide_false, Bool.false_and, high, Bool.and_false]
    · simp only [h, l, decide_false, Bool.false_and]

private theorem length_toBytes (x : U256) : x.toBytes.length = 32 := rfl

/-- The preimage of a node: the tag, that ends at 45, and the children in their order. -/
private theorem node_read {m : Memory} {z i : Nat} {h s : U256} {tag : Bytes} (le : z ≤ 32)
    (tagged : (m.read z (45 - z)).1 = tag) :
    (((m.write (45 + 32 * (i % 2)) h.toBytes).write (77 - 32 * (i % 2)) s.toBytes).read z
      (109 - z)).1 = tag ++ children i h s := by
  have split : 109 - z = (45 - z) + (32 + 32) := by omega
  have place : z + (45 - z) = 45 := by omega
  rw [split, Memory.read_append, Memory.read_append, place]
  have front : (((m.write (45 + 32 * (i % 2)) h.toBytes).write (77 - 32 * (i % 2)) s.toBytes).read z
      (45 - z)).1 = tag := by
    rw [← tagged]
    refine Memory.read_eq_of_agreeOn fun j _ lt => ?_
    rw [Memory.byteAt_write_of_lt (by omega), Memory.byteAt_write_of_lt (by omega)]
  rw [front]
  congr 1
  unfold children
  have own : ((m.write (45 + 32 * (i % 2)) h.toBytes).read (45 + 32 * (i % 2)) 32).1 = h.toBytes :=
    Memory.read_write_exact _ _ h.toBytes
  have other : (((m.write (45 + 32 * (i % 2)) h.toBytes).write (77 - 32 * (i % 2)) s.toBytes).read
      (77 - 32 * (i % 2)) 32).1 = s.toBytes :=
    Memory.read_write_exact _ _ s.toBytes
  have kept : (((m.write (45 + 32 * (i % 2)) h.toBytes).write (77 - 32 * (i % 2)) s.toBytes).read
      (45 + 32 * (i % 2)) 32).1 = h.toBytes := by
    refine Eq.trans (Memory.read_eq_of_agreeOn ?_) own
    refine Memory.agreeOn_write_of_disjoint _ _ _ _ _ ?_
    rw [length_toBytes]
    omega
  rcases Nat.mod_two_eq_zero_or_one i with bit | bit <;> rw [bit] at kept other ⊢
  · exact congrArg₂ (· ++ ·) kept other
  · exact congrArg₂ (· ++ ·) other kept

private theorem node_above {m : Memory} {z i : Nat} {h s : U256} (le : z ≤ 32) (inside : 109 ≤ m.size)
    (whole : 32 ∣ m.size) :
    Above 109 m (((m.write (45 + 32 * (i % 2)) h.toBytes).write (77 - 32 * (i % 2))
      s.toBytes).extend z (109 - z)) :=
  (((Above.refl 109 m).write (by rw [length_toBytes]; omega) inside).write
    (by rw [length_toBytes]; omega) inside).extend (by omega) whole

private theorem node_kept {m : Memory} {z i : Nat} {h s : U256} {tag : Bytes} (le : z ≤ 32)
    (tagged : (m.read z (45 - z)).1 = tag) :
    ((((m.write (45 + 32 * (i % 2)) h.toBytes).write (77 - 32 * (i % 2)) s.toBytes).extend z
      (109 - z)).read z (45 - z)).1 = tag := by
  rw [← tagged]
  refine Memory.read_eq_of_agreeOn fun j _ lt => ?_
  rw [Memory.byteAt_extend, Memory.byteAt_write_of_lt (by omega),
    Memory.byteAt_write_of_lt (by omega)]

/-! ## What is computed -/

/-- The word that `fold` leaves, for a leaf `h` with the index `i` and the hashes of `path`. -/
def foldWord (tag : Bytes) : (i : Nat) → (h : U256) → (path : List U256) → U256
  | _, h, [] => h
  | i, h, s :: path => foldWord tag (i / 2) (tag ++ children i h s).keccak path

/-- The strings that `fold` hashes. -/
def foldActs (tag : Bytes) : (i : Nat) → (h : U256) → (path : List U256) → List Act
  | _, _, [] => []
  | i, h, s :: path =>
    .hash (tag ++ children i h s) :: foldActs tag (i / 2) (tag ++ children i h s).keccak path

/-- The `n` words of the call's input from the position `c` on. -/
def wordsAt (input : Bytes) : (c n : Nat) → List U256
  | _, 0 => []
  | c, n + 1 => Bytes.toU256 (input.sliceD c 32 0) :: wordsAt input (c + 32) n

/-- The number of hashes in the path at `p`: its first byte. -/
def countAt (input : Bytes) (p : Nat) : Nat :=
  ((Bytes.toU256 (input.sliceD p 32 0)).toBytes.getD 0 0).toNat

/-- `w` names a kind of tree, in ASCII with `z` zero bytes before it, and `tag` starts the strings
of its nodes. -/
def Kind (w : U256) (z : Nat) (tag : Bytes) : Prop :=
  z ≤ 32 ∧ (U256.leadingZeros w).toU256 >>> 3 = Nat.toU256 z ∧
    w.toBytes.drop z ++ asciiBytes " merkle tree:" = tag

/-- The number that the program writes for the common part of the tags. -/
private abbrev treeText : U256 := Nat.toU256 2569157708366157840870780790074

/-- The scratch space with the tag of a kind. -/
private theorem kind_read {m : Memory} {w : U256} {z : Nat} {tag : Bytes} (le : z ≤ 32)
    (tagged : w.toBytes.drop z ++ asciiBytes " merkle tree:" = tag) :
    ((((m.write 13 treeText.toBytes).write 0 w.toBytes).extend 572 32).read z (45 - z)).1 =
      tag := by
  have split : 45 - z = (w.toBytes.length - z) + 13 := by rw [length_toBytes]; omega
  have place : z + (w.toBytes.length - z) = 13 + 19 := by rw [length_toBytes]; omega
  rw [split, Memory.read_append, place, ← tagged]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · have := Memory.read_write_drop (m.write 13 treeText.toBytes) 0 z w.toBytes le
    rwa [Nat.zero_add] at this
  · refine Eq.trans (Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ _ _ _ _
      (.inl ?_))) (Eq.trans (Memory.read_write_drop m 13 19 treeText.toBytes (by decide)) ?_)
    · rw [length_toBytes]
    · decide +kernel

/-! ## The routine -/

/-- One hash of the path. -/
private theorem fold_step (fork : Opcodes ctx) {end_ ret h : U256} {c z i : Nat} {m : Memory}
    {tag : Bytes} (room : S.length ≤ 900) (near : c < 2 ^ 255) (zle : z ≤ 32) (small : i < 2 ^ 256)
    (inside : 109 ≤ m.size) (whole : 32 ∣ m.size) (tagged : (m.read z (45 - z)).1 = tag)
    (rest : ∀ m', Above 109 m m' → (m'.read z (45 - z)).1 = tag →
      FuncOpt.Eval R table W ctx At.«fold.test»
        ⟨end_ :: Nat.toU256 (c + 32) :: ret :: Nat.toU256 z :: Nat.toU256 (i / 2) ::
          (tag ++ children i h (Bytes.toU256 (ctx.calldata.sliceD c 32 0))).keccak :: S, m', data⟩
        Code.«fold.test» e k H) :
    FuncOpt.Eval R table W ctx At.«fold.step»
      ⟨end_ :: Nat.toU256 c :: ret :: Nat.toU256 z :: Nat.toU256 i :: h :: S, m, data⟩
      Code.«fold.step» e (200 + k)
      (.hash (tag ++ children i h (Bytes.toU256 (ctx.calldata.sliceD c 32 0))) :: H) := by
  have ⟨push0, shifts, clz, mcopy⟩ := fork
  eval_start
  · unfold Code.«fold.step»
    quiet_steps
    hash_step
    quiet_steps
    rw [branchBit small, toU256_shiftRight small]
    words
    fall Lookup.«fold.test»
    rw [node_read zle tagged, Nat.add_comm 32 c]
    exact rest _ (node_above zle inside whole) (node_kept zle tagged)
  · words
    have cap : ceilDiv (109 - z) 32 ≤ 4 := ceilDiv_le (by omega)
    gas
  · rw [branchBit small]
    words
    rw [node_read zle tagged]

/-- The rest of the path. -/
private theorem fold_loop (fork : Opcodes ctx) {ret : U256} {z : Nat} {tag : Bytes}
    (room : S.length ≤ 900) (zle : z ≤ 32) : ∀ {n c i : Nat} {h : U256} {m : Memory},
    c + 32 * n < 2 ^ 255 → i < 2 ^ 256 → 109 ≤ m.size → 32 ∣ m.size →
    (m.read z (45 - z)).1 = tag →
    (∀ m', Above 109 m m' →
      FuncOpt.Eval R table W ctx At.«fold.test»
        ⟨Nat.toU256 (c + 32 * n) :: Nat.toU256 (c + 32 * n) :: ret :: Nat.toU256 z ::
          Nat.toU256 (i / 2 ^ n) :: foldWord tag i h (wordsAt ctx.calldata c n) :: S, m', data⟩
        Code.«fold.test» e k H) →
    FuncOpt.Eval R table W ctx At.«fold.test»
      ⟨Nat.toU256 (c + 32 * n) :: Nat.toU256 c :: ret :: Nat.toU256 z :: Nat.toU256 i :: h :: S,
        m, data⟩
      Code.«fold.test» e (240 * n + k) (foldActs tag i h (wordsAt ctx.calldata c n) ++ H) := by
  intro n
  induction n with
  | zero =>
    intro c i h m _ _ _ _ _ rest
    have := rest m (.refl ..)
    rw [Nat.pow_zero, Nat.div_one] at this
    rw [Nat.mul_zero, Nat.zero_add]
    exact this
  | succ n ih =>
    intro c i h m far small inside whole tagged rest
    eval_start
    · unfold Code.«fold.test»
      quiet_steps
      take (fun same => ?_) to Lookup.«fold.step»
      · refine fold_step (k := 240 * n + k) (H := foldActs tag (i / 2) (tag ++ children i h
          (Bytes.toU256 (ctx.calldata.sliceD c 32 0))).keccak (wordsAt ctx.calldata (c + 32) n) ++ H)
          fork room (by omega) zle small inside whole tagged fun m' above tagged' => ?_
        have shift : c + 32 * (n + 1) = c + 32 + 32 * n := by omega
        rw [shift]
        refine ih (by omega) (by omega) (above.size ▸ inside) (above.size ▸ whole) tagged'
          fun m'' above' => ?_
        have := rest m'' (above.trans above' (Nat.le_refl _))
        rw [shift, Nat.pow_succ', ← Nat.div_div_eq_div_mul] at this
        exact this
      · have := congrArg U256.toNat (xor_eq_zero.mp same)
        rw [U256.toNat_toU256_of_lt (by omega), U256.toNat_toU256_of_lt (by omega)] at this
        omega
    · omega
    · exact List.Subset.refl _

/-- The code after the last test of the path, where only the way back is left. -/
noncomputable abbrev foldEnd : FuncOpt := Code.«fold.test».skip 13

/-- The start of `fold`, up to the check that the path lies in the proof. -/
private theorem fold_start (fork : Opcodes ctx) {ret w h : U256} {p i z : Nat} {m : Memory}
    {tag : Bytes} (room : S.length ≤ 900) (kind : Kind w z tag) (near : p < 2 ^ 200)
    (inside : 604 ≤ m.size) (whole : 32 ∣ m.size)
    (rest : ∀ m', Above 109 m m' → (m'.read z (45 - z)).1 = tag →
      FuncOpt.Eval R table W ctx At.«fold»
        ⟨U256.ltCheck (m.wordAt 572) (Nat.toU256 (p + 1 + 32 * countAt ctx.calldata p)) ::
          Nat.toU256 (p + 1 + 32 * countAt ctx.calldata p) :: Nat.toU256 (p + 1) :: ret ::
          Nat.toU256 z :: Nat.toU256 i :: h :: S, m', data⟩
        (.jumpIf At.«bounds» (.call At.«fold.test»)) e k H) :
    FuncOpt.Eval R table W ctx At.«fold»
      ⟨ret :: w :: Nat.toU256 p :: Nat.toU256 i :: h :: S, m, data⟩ Code.«fold» e (100 + k) H := by
  have ⟨push0, shifts, clz, mcopy⟩ := fork
  obtain ⟨zle, start, tagged⟩ := kind
  eval_start
  · unfold Code.«fold»
    quiet_steps
    have few : countAt ctx.calldata p < 256 := UInt8.toNat_lt _
    have end_ : (List.getD (Bytes.toU256 (ctx.calldata.sliceD p 32 0)).toBytes 0 0).toNat =
      countAt ctx.calldata p := rfl
    simp only [start, byte_word, U256.toNat_toU256_of_lt (show p < 2 ^ 256 by omega)]
    rw [end_, toU256_shiftLeft (Nat.lt_trans few (by decide))]
    words
    have above : Above 109 m ((m.write 13 treeText.toBytes).write 0 w.toBytes) :=
      ((Above.refl 109 m).write (by rw [length_toBytes]; omega) (by omega)).write
        (by rw [length_toBytes]; omega) (by omega)
    have place : countAt ctx.calldata p * 2 ^ 5 + (1 + p) = p + 1 + 32 * countAt ctx.calldata p := by
      omega
    have stop : Bytes.toU256 (((m.write 13 treeText.toBytes).write 0 w.toBytes).read 572 32).1 =
      m.wordAt 572 := above.wordAt (by omega)
    rw [stop, place, Nat.add_comm 1 p]
    exact rest _ (above.extend (by omega) whole) (kind_read zle tagged)
  · gas
  · exact List.Subset.refl _

/-- **`fold` climbs to the root** and goes back to its caller at `g`, with the root and the position
after the path on the stack. -/
theorem fold_run (fork : Opcodes ctx) {ret w h : U256} {p i z j : Nat} {g : FuncOpt} {m : Memory}
    {tag : Bytes} (way : Returns At.«fold.test» foldEnd ret j g) (room : S.length ≤ 900)
    (kind : Kind w z tag) (near : p < 2 ^ 200) (small : i < 2 ^ 256) (inside : 604 ≤ m.size)
    (whole : 32 ∣ m.size)
    (stop : p + 1 + 32 * countAt ctx.calldata p ≤ (m.wordAt 572).toNat)
    (short : i / 2 ^ countAt ctx.calldata p = 0)
    (rest : ∀ m', Above 109 m m' → FuncOpt.Eval R table W ctx j
      ⟨foldWord tag i h (wordsAt ctx.calldata (p + 1) (countAt ctx.calldata p)) ::
        Nat.toU256 (p + 1 + 32 * countAt ctx.calldata p) :: S, m', data⟩ g e k H) :
    FuncOpt.Eval R table W ctx At.«fold»
      ⟨ret :: w :: Nat.toU256 p :: Nat.toU256 i :: h :: S, m, data⟩ Code.«fold» e
      (240 * countAt ctx.calldata p + 510 + k)
      (foldActs tag i h (wordsAt ctx.calldata (p + 1) (countAt ctx.calldata p)) ++ H) := by
  have few : countAt ctx.calldata p < 256 := UInt8.toNat_lt _
  refine .weaken (fold_start fork room kind near inside whole fun m₁ above₁ tagged =>
    .pass (U256.ltCheck_eq_zero_of_toNat_le ?_) (by stack_room) <|
      .call_ Lookup.«fold.test» rfl (by stack_room) <|
        fold_loop (k := 380 + k) (H := H) fork room kind.1 (by omega) small
          (by have := above₁.size; omega) (above₁.size ▸ whole) tagged fun m₂ above₂ => ?_)
    (by omega) (List.Subset.refl _)
  · rw [U256.toNat_toU256_of_lt (by omega)]
    exact stop
  have ⟨push0, shifts, clz, mcopy⟩ := fork
  rw [short]
  eval_start
  · unfold Code.«fold.test»
    quiet_steps
    pass xor_eq_zero.mpr rfl
    quiet_steps
    pass rfl
    iterate 4 quiet_step
    exact way.eval (by stack_room) (rest m₂ (above₁.trans above₂ (Nat.le_refl _)))
  · gas
  · exact List.Subset.refl _

/-- **`fold` reverts** if the path does not lie in the proof, or is too short for the index. -/
theorem fold_stuck (fork : Opcodes ctx) {ret w h : U256} {p i z : Nat} {m : Memory}
    {tag : Bytes} (room : S.length ≤ 900) (kind : Kind w z tag) (near : p < 2 ^ 200)
    (small : i < 2 ^ 256) (inside : 604 ≤ m.size) (whole : 32 ∣ m.size)
    (bad : p + 1 + 32 * countAt ctx.calldata p ≤ (m.wordAt 572).toNat →
      i / 2 ^ countAt ctx.calldata p ≠ 0) :
    FuncOpt.Eval R table W ctx At.«fold»
      ⟨ret :: w :: Nat.toU256 p :: Nat.toU256 i :: h :: S, m, data⟩ Code.«fold» .stuck 0 [] := by
  have few : countAt ctx.calldata p < 256 := UInt8.toNat_lt _
  have end_ : (Nat.toU256 (p + 1 + 32 * countAt ctx.calldata p)).toNat = _ :=
    U256.toNat_toU256_of_lt (by omega)
  have ⟨push0, shifts, clz, mcopy⟩ := fork
  by_cases stop : p + 1 + 32 * countAt ctx.calldata p ≤ (m.wordAt 572).toNat
  · refine (fold_start fork room kind near inside whole fun m₁ above₁ tagged =>
      .pass (U256.ltCheck_eq_zero_of_toNat_le (by rw [end_]; exact stop)) (by stack_room) <|
        .call_ Lookup.«fold.test» rfl (by stack_room) <|
          fold_loop (k := 0) (H := []) fork room kind.1 (by omega) small
            (by have := above₁.size; omega) (above₁.size ▸ whole) tagged fun m₂ above₂ => ?_).stuck
    stuck_start
    unfold Code.«fold.test»
    quiet_steps
    pass xor_eq_zero.mpr rfl
    quiet_steps
    take (fun zero => bad stop ?_) to Lookup.«reason»
    · exact reason_stuck fork (by stack_room) _
    · have := congrArg U256.toNat zero
      rwa [U256.toNat_toU256_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) small)] at this
  · exact (fold_start fork room kind near inside whole fun m₁ _ _ =>
      .take (U256.ltCheck_ne_zero_of_toNat_lt (by rw [end_]; omega)) Lookup.«bounds»
        (by stack_room) (bounds_stuck fork (by stack_room))).stuck

/-! ## Two callers -/

theorem instruction_kind : Kind (Nat.toU256 0x496e737472756374696f6e) 21
    (asciiBytes "Instruction merkle tree:") := by
  unfold Kind
  decide +kernel

theorem function_kind : Kind (Nat.toU256 0x46756e6374696f6e) 24
    (asciiBytes "Function merkle tree:") := by
  unfold Kind
  decide +kernel

theorem instruction_way : Returns At.«fold.test» foldEnd (Nat.toU256 1) At.«$ret.fold:1»
    (Code.«$ret.fold:1».skip 1) := ⟨rfl, rfl, by decide⟩

theorem function_way : Returns At.«fold.test» foldEnd (Nat.toU256 2) At.«$ret.fold:2»
    (Code.«$ret.fold:2».skip 1) := ⟨rfl, rfl, by decide⟩

end Blanc.NativePilot.Nitro
