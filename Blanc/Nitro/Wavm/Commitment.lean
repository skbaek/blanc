import Jaune.Hash
import Blanc.Chain.Slots
import Mathlib.Data.Nat.Log

/-!
# Nested hashes and Merkle trees

Nitro commits to a machine by a hash of hashes. A `Commitment` writes such a hash out with every
inner hash still open. One definition then gives both the bytes of the hash (`Commitment.bytes`)
and the list of all byte strings that are hashed to get it (`Commitment.hashed`), which is the
list that a collision premise has to speak about.

Source: `arbitrator/prover/src/merkle.rs` of Nitro `v3.6.2`.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain

/--
A byte string written out with the hashes inside it still open.
-/
inductive Commitment where
  /-- These bytes as they are. -/
  | raw (content : Bytes)
  /-- The bytes of `first`, followed by those of `second`. -/
  | append (first second : Commitment)
  /-- The 32 bytes of the Keccak-256 hash of `content`. -/
  | keccak (content : Commitment)

namespace Commitment

-- `a ++ b` joins two parts.
instance : Append Commitment := ⟨append⟩

-- A text stands for its ASCII bytes. Nitro starts what it hashes with such a text, its tag.
instance : Coe String Commitment := ⟨fun text => raw (asciiBytes text)⟩

-- Bytes stand for themselves.
instance : Coe Bytes Commitment := ⟨raw⟩

/--
The bytes themselves, with every hash worked out.
-/
def bytes : Commitment → Bytes
  -- Plain bytes are left as they are.
  | raw content => content
  -- Two parts are joined.
  | append first second => first.bytes ++ second.bytes
  -- A hash is worked out and gives 32 bytes.
  | keccak content => (Bytes.keccak content.bytes).toBytes

/--
Every byte string that is hashed when the bytes are worked out.
-/
def hashed : Commitment → List Bytes
  -- Nothing is hashed in plain bytes.
  | raw _ => []
  -- What is hashed in either part is hashed in the whole.
  | append first second => first.hashed ++ second.hashed
  -- The hash adds its own content to what is hashed inside.
  | keccak content => content.bytes :: content.hashed

end Commitment

/--
`value` as `size` bytes, the most significant first. Higher digits that do not fit are dropped.
-/
def bigEndian : (size value : Nat) → Bytes
  -- No room is left for a digit.
  | 0, _ => []
  -- The last byte is the lowest digit in base 256, and the others are the bytes before it.
  | size + 1, value => bigEndian size (value / 256) ++ [UInt8.ofNat value]

/--
The number that `bytes` write, the least significant byte first.
-/
def littleEndianValue : (bytes : Bytes) → Nat
  -- No bytes write zero.
  | [] => 0
  -- The first byte is the lowest digit in base 256.
  | first :: rest => first.toNat + 256 * littleEndianValue rest

/--
Thirty-two zero bytes. Nitro uses them for the hash of an empty stack and of an unused leaf.
-/
def zeroHash : Commitment := .raw (List.replicate 32 0)

/--
The node at position `index` of the layer `height` above the leaves in a Merkle tree, where
`leaf i` is the leaf at position `i` and `tag` starts everything that the tree hashes.
-/
def merkleNode (tag : String) (leaf : Nat → Commitment) : (height index : Nat) → Commitment
  -- The lowest layer holds the leaves.
  | 0, index => leaf index
  -- Any other node is the hash of its two children, the left one first.
  | height + 1, index =>
    .keccak (tag ++ merkleNode tag leaf height (2 * index) ++
      merkleNode tag leaf height (2 * index + 1))

/--
Some strings one after the other.
-/
def join : (parts : List Commitment) → Commitment
  -- No parts give no bytes.
  | [] => .raw []
  -- The first part comes before the others.
  | first :: rest => first ++ join rest

/--
The leaf at a position of a Merkle tree over `leaves`. It is `zeroHash` where the tree is unused.
-/
def leafAt (leaves : List Commitment) (position : Nat) : Commitment :=
  leaves.getD position zeroHash

/--
The root of the lowest Merkle tree that has room for `leaves`. The root of no leaves is
`zeroHash`, and that of a single leaf is this leaf.
-/
def merkleRoot (tag : String) (leaves : List Commitment) : Commitment :=
  -- A tree of height `h` has room for `2 ^ h` leaves, so its height is the logarithm rounded up.
  merkleNode tag (leafAt leaves) (Nat.clog 2 leaves.length) 0

/--
The hash of a stack with these items, given by their hashes, the top first: each item is hashed
together with the hash of what lies below it.
-/
def stackHash (tag : String) : (items : List Commitment) → Commitment
  -- The hash of an empty stack is zero.
  | [] => zeroHash
  -- The top item is hashed with the stack below it.
  | top :: below => .keccak (tag ++ top ++ stackHash tag below)

end Blanc.Nitro
