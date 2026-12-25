import Blanc.NativePilot.Nitro.Proof.Basic
import Blanc.Nitro.Check.Reading

/-!
# The Merkle fold of the native verifier

`fold` climbs from a leaf to a root over the hashes that lie in the proof.
-/

namespace Blanc.NativePilot.Nitro

open Jaune Blanc.Lift Blanc.Nitro Blanc.NativePilot.Compiler

variable {R : CallRule} {W : World} {ctx : CallContext} {S : List U256} {data : Bytes}
  {e : End} {k : Nat} {H : List Bytes}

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
          (Nat.pow_le_pow_right (m := 1) Nat.two_pos (by omega))
      simp only [h, decide_false, Bool.false_and, high, Bool.and_false]
    · simp only [h, l, decide_false, Bool.false_and]

private theorem half {i : Nat} (small : i < 2 ^ 256) :
    Nat.toU256 i >>> 1 = Nat.toU256 (i / 2) := by
  apply U256.toNat_inj
  rw [U256.toNat_shiftRight, U256.toNat_toU256_of_lt small, U256.toNat_toU256_of_lt (by omega),
    Nat.shiftRight_eq_div_pow]

/-- The preimage of a node: the tag, that ends at 45, and the children in their order. -/
private theorem node_read {m : Memory} {z i : Nat} {h s : U256} {tag : Bytes} (le : z ≤ 32)
    (tagged : (m.read z (45 - z)).1 = tag) :
    (((m.write (45 + 32 * (i % 2)) h.toBytes).write (77 - 32 * (i % 2)) s.toBytes).read z
      (109 - z)).1 = tag ++ children i h s := by
  have word : ∀ x : U256, x.toBytes.length = 32 := fun _ => rfl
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
    rw [word]
    omega
  rcases Nat.mod_two_eq_zero_or_one i with bit | bit <;> rw [bit] at kept other ⊢
  · exact congrArg₂ (· ++ ·) kept other
  · exact congrArg₂ (· ++ ·) other kept

/-- One hash of the path. -/
private theorem fold_step (fork : Opcodes ctx) {end_ ret h : U256} {c z i : Nat} {m : Memory}
    {tag : Bytes} (room : S.length ≤ 900) (cle : c < 2 ^ 255) (zle : z ≤ 32) (small : i < 2 ^ 256)
    (inside : 109 ≤ m.size) (whole : 32 ∣ m.size) (tagged : (m.read z (45 - z)).1 = tag)
    (rest : ∀ m', Above 109 m m' → (m'.read z (45 - z)).1 = tag →
      FuncOpt.Eval R table W ctx At.«fold.test»
        ⟨end_ :: Nat.toU256 (c + 32) :: ret :: Nat.toU256 z :: Nat.toU256 (i / 2) ::
          (tag ++ children i h (Bytes.toU256 (ctx.calldata.sliceD c 32 0))).keccak :: S, m', data⟩
        Code.«fold.test» e k H) :
    FuncOpt.Eval R table W ctx At.«fold.step»
      ⟨end_ :: Nat.toU256 c :: ret :: Nat.toU256 z :: Nat.toU256 i :: h :: S, m, data⟩
      Code.«fold.step» e (200 + k)
      ((tag ++ children i h (Bytes.toU256 (ctx.calldata.sliceD c 32 0))) :: H) := by
  obtain ⟨push0, shifts, clz, mcopy⟩ := fork
  refine .weaken (c := ?c) (H := ?H) ?ev ?le ?sub
  case ev =>
    unfold Code.«fold.step»
    quiet_steps
    simp only [pushedWord, literalToNat]
    trace_state
    sorry
  all_goals sorry

end Blanc.NativePilot.Nitro
