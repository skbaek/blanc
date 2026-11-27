import Blanc.Chain.History

/-!
# The pieces of the hash premise that name no contract

The byte string a `KECCAK256` step hashes, read off the visit of a history's point, and the offsets
a record's words lie at from its hash. (Moved unchanged from the Uniswap v4 ledger, goal
`blanc-uniswap-line-v1`; the premise itself (`SlotsApart`) names the paying contract's frames and
its transient constants and has not moved.)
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

end Blanc.Chain
