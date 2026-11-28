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

end Blanc.Chain
