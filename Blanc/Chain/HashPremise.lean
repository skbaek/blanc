import Blanc.Chain.History
import Blanc.Chain.Slots
import Blanc.Chain.Account

/-!
# The hash premise for a contract

The byte string a `KECCAK256` step hashes, read off the visit of a history's point; the offsets a
record's words lie at from its hash; the preimages a contract's frames hash over a stretch of a
history; and the hash premise over them, for a contract at address `m` with constant preimages
`consts` and plain slots `0` to `fixed − 1`.

Moved from the Uniswap v4 ledger, goal `blanc-uniswap-line-v1`: `hashedAt?` and `slotOffsets`
unchanged (hoist); `spanPre` and `SlotsApart` parametrised by the contract (episode
`mac-uni-param-20261128`), where they named the PoolManager's frames, its four transient constants
and its seven plain slots.
-/

namespace Blanc.Chain

open Jaune

/-- The byte string a `KECCAK256` step hashes, when the visit's step is one. -/
def hashedAt? (v : Frame.Run.Visit) : Option Bytes :=
  match v.node.start.getOp, v.node.start.state.machine.stack with
  | some (.next (.plain .keccak256)), off :: size :: _ =>
    some (v.node.start.state.machine.memory.read off.toNat size.toNat).1
  | _, _ => none

/-- The offsets a record's words lie at from its hash (`0` to `7`), and `−1` (the transient
constants are `keccak(s) − 1`). -/
def slotOffsets : List Nat := List.range 8 ++ [2 ^ 256 - 1]

/-- The preimages the frames running as `m` hash at the places from `p` to `q` (every executed step,
kept or not). -/
def spanPre (m : Address) (hist : History) (p q : hist.Place) : List Bytes :=
  ((hist.points.zipIdx).filter fun (_, j) => p.val ≤ j ∧ j ≤ q.val).filterMap fun (pt, _) =>
    match pt.visit with
    | some v => if RunsAs m v.node.start.context = true then hashedAt? v else none
    | none => none

/-- **The hash premise** for the contract at `m` over logical keys: the preimages `m`'s frames hash
from `p` to `q`, the listed preimages of the words a statement reads, and the contract's constant
preimages `consts` (strings its code hashes at compile time) have pairwise distinct words at every
record offset (`slotOffsets`), and none is one of the contract's plain slots `0` to `fixed − 1`.
Persistent and transient storage are separate spaces; the premise asks distinctness across both,
which is stronger than needed and is a collision assumption all the same. -/
def SlotsApart (m : Address) (consts : List Bytes) (fixed : Nat) (hist : History) (p q : hist.Place)
    (listed : List Bytes) : Prop :=
  let P := spanPre m hist p q ++ listed ++ consts
  (∀ x ∈ P, ∀ y ∈ P, ∀ i ∈ slotOffsets, ∀ j ∈ slotOffsets, hashSlot x i = hashSlot y j → x = y ∧ i = j) ∧
    ∀ x ∈ P, ∀ i ∈ slotOffsets, ∀ n < fixed, hashSlot x i ≠ n

/-- The hash premise reads the listed preimages by membership only: two lists with the same members
give the same premise (so their order and repetitions do not matter). -/
theorem slotsApart_congr {m : Address} {consts : List Bytes} {fixed : Nat} {hist : History}
    {p q : hist.Place} {L L' : List Bytes} (h : ∀ x, x ∈ L ↔ x ∈ L') :
    SlotsApart m consts fixed hist p q L → SlotsApart m consts fixed hist p q L' := by
  unfold SlotsApart
  intro ⟨h1, h2⟩
  have hP : ∀ x, x ∈ spanPre m hist p q ++ L' ++ consts → x ∈ spanPre m hist p q ++ L ++ consts := by
    intro x hx
    simp only [List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr ((h x).2 hx))
    · exact Or.inr hx
  exact ⟨fun x hx y hy i hi j hj he => h1 x (hP x hx) y (hP y hy) i hi j hj he,
    fun x hx i hi n hn => h2 x (hP x hx) i hi n hn⟩

end Blanc.Chain
