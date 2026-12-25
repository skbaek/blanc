import Blanc.Nitro.Wavm.Encoding

/-!
# Reading a proof

`check` is what both one-step verifiers do with the bytes of a proof. It is internal: each program
is proved to compute it, and it is proved once against the rule for one step.

The programs keep a position in the proof. The model keeps the bytes from that position on, so
that a read takes bytes off the front. Together with them goes a list of the strings whose Keccak
digest was compared with something. No collision in this list is what the proof against the rule
assumes, and each program hashes all of them.

`none` always means that the program returns no hash. Which revert it is does not matter.
-/

namespace Blanc.Nitro

open Jaune

/-- The word that the bytes of a commitment write. A hash gives the hash itself. -/
def Commitment.digest (commitment : Commitment) : Hash32 := Bytes.toU256 commitment.bytes

namespace Check

/-- The word with every bit set. The programs call it `NO_STACK_HASH` and `NO_RECOVERY_PC`. -/
def absent : Hash32 := Bytes.toU256 (List.replicate 32 255)

/-- What is left of a proof, and what has been checked so far. -/
structure Proof where
  /-- The bytes not read yet. -/
  rest : Bytes
  /-- The strings whose Keccak-256 digest was compared, and those that this digest is made from. -/
  opened : List Bytes := []
  /-- The strings whose SHA-256 digest was compared. -/
  sha256 : List Bytes := []
  /-- The inputs that the point evaluation precompile accepted. -/
  points : List Bytes := []
  /-- The accumulators that the Bridge was asked for. -/
  questions : List (Inbox × BitVec 64) := []
  /-- How many bytes `take` has read. Every layer of a path takes 32 bytes, every value 33 and every
  instruction 34, so this bounds what a program repeats. The bytes read by `remaining`, the
  content of a preimage or a message, are not counted. -/
  taken : Nat := 0
  /-- How many layers of Merkle paths were hashed. A path that is used twice counts twice. -/
  folds : Nat := 0
  /-- How many values the two windows of the machine show. -/
  values : Nat := 0

/-- A part of the check that reads the proof. -/
abbrev Reading := StateT Proof Option

namespace Reading

/-- No hash is returned. -/
def refuse {α : Type} : Reading α := fun _ => none

/-- No hash is returned unless this holds. -/
def require (holds : Prop) [Decidable holds] : Reading Unit :=
  if holds then pure () else refuse

/-- The value in `x`. No hash is returned if there is none. -/
def orRefuse {α : Type} : (x : Option α) → Reading α
  | some value => pure value
  | none => refuse

/-- The next `size` bytes. Deployed: the bound check of `proof[offset]`. Native: `bounds`. -/
def take (size : Nat) : Reading Bytes := fun proof =>
  if size ≤ proof.rest.length then
    some (proof.rest.take size, { proof with rest := proof.rest.drop size, taken := proof.taken + size })
  else none

/-- All bytes that are left. Deployed: `proof[proofOffset:]`. Native: the copy in `input.body`. -/
def remaining : Reading Bytes := fun proof => some (proof.rest, { proof with rest := [] })

/-- A number of `size` bytes. Deployed: `Deserialize.u8`, `u16`, `u32`, `u64`. -/
def number (size : Nat) : Reading Nat := return Bytes.toNat (← take size)

/-- A number of 32 bits. Deployed: `Deserialize.u32`. -/
def index : Reading Index := return .ofNat 32 (← number 4)

/-- A word. Deployed: `Deserialize.b32`, `u256`. -/
def word : Reading Hash32 := return Bytes.toU256 (← take 32)

/-- As many items as given. -/
def many {α : Type} (item : Reading α) : (count : Nat) → Reading (List α)
  | 0 => return []
  | count + 1 => do
    let first ← item
    let rest ← many item count
    return first :: rest

/-- Note that the strings of a commitment were hashed for a comparison to come. -/
def note (shown : Commitment) : Reading Unit := fun proof =>
  some ((), { proof with opened := proof.opened ++ shown.hashed })

/-- Note that a Merkle path of this many layers was hashed. -/
def folded (layers : Nat) : Reading Unit := modify fun proof =>
  { proof with folds := proof.folds + layers }

/-- Note that this many values are shown. -/
def counted (values : Nat) : Reading Unit := modify fun proof =>
  { proof with values := proof.values + values }

/-- No hash is returned unless the bytes of `shown` are the expected ones. -/
def compare (shown : Commitment) (expected : Bytes) : Reading Unit := do
  require (shown.bytes = expected)
  note shown

/-- The hashes next to the path in a Merkle tree, the lowest first. Deployed:
`Deserialize.merkleProof`. Native: the length byte and the bound check at the start of `fold`. -/
def path : Reading (List Hash32) := do many word (← number 1)

end Reading

/-- The node of a Merkle tree above two others. -/
def node (tag : String) (left right : Commitment) : Commitment := .keccak (tag ++ left ++ right)

/-- The root of a Merkle tree, from a leaf and the hashes next to its path. There is none if the
path is too short for the position. Deployed: `MerkleProofLib.computeRootUnsafe`. Native: `fold`,
with `fold.step` for each hash and `fold.test`. -/
def fold (tag : String) : (index : Nat) → (leaf : Commitment) → (path : List Hash32) →
    Option Commitment
  | index, leaf, [] => if index = 0 then some leaf else none
  | index, leaf, sibling :: path =>
    let above := if index % 2 = 0 then node tag leaf (word sibling) else node tag (word sibling) leaf
    fold tag (index / 2) above path

/-- Read a path that shows a leaf in the tree with this root. Deployed: a `computeRootFrom...`
with its `require`. Native: a call of `fold` with the comparison after it. -/
def openLeaf (tag : String) (index : Nat) (leaf : Commitment) (root : Hash32) :
    Reading (List Hash32) := do
  let path ← Reading.path
  let shown ← Reading.orRefuse (fold tag index leaf path)
  Reading.folded path.length
  Reading.compare shown root.toBytes
  return path

/-- The hash of a stack with these items, the top first, above a part given by its hash. -/
def stackOn (tag : String) (below : Commitment) : (items : List Commitment) → Commitment
  | [] => below
  | top :: rest => .keccak (tag ++ top ++ stackOn tag below rest)

end Check

end Blanc.Nitro
