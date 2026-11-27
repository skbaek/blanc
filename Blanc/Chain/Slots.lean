import Jaune.Hash
import Jaune.Types
import Blanc.CL.Width

/-!
# Words, hash slots and calldata, as the EVM and the Solidity ABI define them

Contract-neutral helpers: a number as a 32-byte word, a keccak hash slot at an offset, the preimage of
a mapping key, a bit field of a word, a function selector and the words of a calldata or a reply
(moved unchanged from the Uniswap v4 layout, goal `blanc-uniswap-line-v1`).
-/

namespace Blanc.Chain

open Jaune

/-- A natural number as a 32-byte big-endian word (taken modulo `2^256`). -/
def wordOf (x : Nat) : Bytes := x.toU256.toBytes

/-- An address as a left-padded 32-byte word. -/
def addrWord (a : Address) : Bytes := a.toU256.toBytes

/-- A signed value as its two's-complement 32-byte word. -/
def intWord (x : Int) : Bytes := wordOf (Blanc.CL.wrapU 256 x)

/-- The Keccak-256 of a byte string as a number below `2^256` (Jaune's `Bytes.keccak`, which the
`KECCAK256` instruction computes: `MemoryEffect.apply_digest`). -/
def keccakN (pre : Bytes) : Nat := pre.keccak.toNat

/-- A slot at an offset from a hash: `keccak(pre) + off` modulo `2^256`. -/
def hashSlot (pre : Bytes) (off : Nat) : Nat := (keccakN pre + off) % 2 ^ 256

/-- The preimage of `mapping(K => V)`'s slot for a key word at base slot `base`. -/
def mapPre (key : Bytes) (base : Nat) : Bytes := key ++ wordOf base

/-- The ASCII bytes of a string. -/
def asciiBytes (s : String) : Bytes := s.toUTF8.toList

/-- A transient constant of the source, `bytes32(uint256(keccak256(s)) - 1)`. -/
def stringSlot (s : String) : Nat := (keccakN (asciiBytes s) + (2 ^ 256 - 1)) % 2 ^ 256

/-- Bits `[lo, lo + n)` of a word. -/
def bits (x lo n : Nat) : Nat := x / 2 ^ lo % 2 ^ n

/-- A word's low 160 bits as an address. -/
def wordAddr (x : Nat) : Address := (bits x 0 160).toU256.toAddress

/-- The four-byte selector of a function signature, `bytes4(keccak256(sig))`, as a number. -/
def selector (sig : String) : Nat := keccakN (asciiBytes sig) / 2 ^ 224

/-- The selector of a calldata (its first four bytes, right-padded). -/
def calldataSelector (cd : Bytes) : Nat := (Bytes.toU256 ((cd ++ List.replicate 4 0).take 4)).toNat

/-- The `k`-th ABI word after the selector, read as `CALLDATALOAD` reads (right-padded). -/
def calldataWord (cd : Bytes) (k : Nat) : Nat :=
  (Bytes.toU256 ((cd.drop (4 + 32 * k) ++ List.replicate 32 0).take 32)).toNat

/-- The first word of a reply, as `abi.decode` reads it. -/
def replyWord (out : Bytes) (k : Nat) : Nat := (Bytes.toU256 ((out.drop (32 * k) ++ List.replicate 32 0).take 32)).toNat

end Blanc.Chain
