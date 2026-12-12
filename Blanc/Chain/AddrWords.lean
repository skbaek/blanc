import Blanc.Chain.Slots

/-!
# Address words read back (statements and proofs)

Goal `blanc-uniswap-line-v1`, unit G1 (episode mac-uni-gen-g1-20261128). Contract-neutral facts
about `addrWord` (an address as a left-padded 32-byte word) and `wordAddr` (a word's low 160 bits
as an address), for the transient-drop transport at a settlement: a two-word preimage
`addrWord a ++ addrWord c` reads back `a` from its first word and `c` from its second.

The word reader is written out as Blanc's `Blanc.V4.Proof.wordAt` defines it
(`(Bytes.toU256 ((x.drop (32 * i)).take 32)).toNat`), so that this shared module imports no
contract: each statement here is `wordAt`'s unfolding, and `Blanc.V4.Proof.OwedCreator` restates
them through `wordAt` itself. Built on Jaune's `U256.toU256_toBytes`, `U256.length_toBytes`,
`toU256_toNat` and `toAddress_toU256`.
-/

namespace Blanc.Chain

open Jaune

/-! ## Statements -/

/-- **An address word reads back as its address** (`wordAddr ∘ toU256 ∘ addrWord = id`). -/
def WordAddrAddrWordStatement : Prop :=
  ∀ a : Address, wordAddr (Bytes.toU256 (addrWord a)).toNat = a

/-- **The first word of a string that starts with an address word** reads back as the address. -/
def WordAddrWord0Statement : Prop :=
  ∀ (a : Address) (rest : Bytes), wordAddr (Bytes.toU256 (((addrWord a ++ rest).drop (32 * 0)).take 32)).toNat = a

/-- **The second word of two address words** reads back as the second address. -/
def WordAddrWord1Statement : Prop :=
  ∀ a c : Address, wordAddr (Bytes.toU256 (((addrWord a ++ addrWord c).drop (32 * 1)).take 32)).toNat = c

/-! ## Proofs -/

/-- Widening an address to an EVM word preserves its numeric value. -/
theorem addressWord_toNat (a : Address) : a.toU256.toNat = a.toNat := by
  simp only [Address.toU256, U256.toNat, U128.toNat, Address.toNat, UInt32.toNat_toUInt64,
    UInt64.toNat_zero, Nat.zero_shiftLeft, Nat.zero_or]

theorem addrWord_length (a : Address) : (addrWord a).length = 32 := U256.length_toBytes _

theorem toU256_addrWord (a : Address) : Bytes.toU256 (addrWord a) = a.toU256 := U256.toU256_toBytes _

/-- An address's word is below `2^160`. -/
theorem Address.toU256_toNat_lt (a : Address) : a.toU256.toNat < 2 ^ 160 := by
  rcases a with ⟨hi, lo⟩
  have hhi : hi.toNat < 2 ^ 32 := hi.toBitVec.isLt
  have hlo : lo.toNat < 2 ^ 128 := U128.toNat_lt
  have h : (Address.toU256 (hi, lo)).toNat = hi.toUInt64.toNat * 2 ^ 128 + lo.toNat := by
    change ((((0 : UInt64).toNat <<< 64 ||| hi.toUInt64.toNat) <<< 128) ||| lo.toNat) = _
    rw [UInt64.toNat_zero, Nat.zero_shiftLeft, Nat.zero_or,
      ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq]
  rw [h, UInt32.toNat_toUInt64]
  omega

/-- An address's number reads back, through `wordAddr`, as the address. -/
theorem wordAddr_toNat (a : Address) : wordAddr a.toU256.toNat = a := by
  unfold wordAddr bits
  rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (Address.toU256_toNat_lt a), toU256_toNat,
    toAddress_toU256]

theorem wordAddr_addrWord : WordAddrAddrWordStatement := fun a => by
  rw [toU256_addrWord, wordAddr_toNat]

theorem wordAddr_word0 : WordAddrWord0Statement := fun a rest => by
  rw [Nat.mul_zero, List.drop_zero, List.take_left' (addrWord_length a)]
  exact wordAddr_addrWord a

theorem wordAddr_word1 : WordAddrWord1Statement := fun a c => by
  rw [Nat.mul_one, List.drop_left' (addrWord_length a),
    List.take_of_length_le (le_of_eq (addrWord_length c))]
  exact wordAddr_addrWord c

end Blanc.Chain
