import Blanc.Composition.Uniswap.V4.Usdc.UpgraderConduct
import Blanc.Lift.Usdc.UpgraderV2.CheckTrie

/-! # The USDC V2 upgrader keeps its slots 2 and 3 and delegates nowhere

`upgraderV2_keeps`: `ProxyWindows.UpgraderKeeps` for the V2 upgrader's runtime
(`Blanc.Lift.Usdc.UpgraderV2.code`), by `UpgraderWalkCommon`'s `Walk.keeps`, the argument of
`UpgraderConduct.upgraderV2_2_keeps`: a census of the instruction starts up to the `0xfe` that
ends the runtime (no `DELEGATECALL` or `CALLCODE`, one `SSTORE`, in `Ownable._setOwner`),
`spine_bound` keeping every spine node at or below that `0xfe`, and a backward read of the fifteen
straight-line instructions before the `SSTORE` to the `PUSH1 0` its key comes from. The instruction
sequence is the V2.2 upgrader's, at other positions (Circle's `AbstractV2Upgrader`, solc 0.6.12).
-/

namespace Blanc.V4.Usdc.UpgraderConduct

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline Blanc.V4.Usdc.ProxyWalk
  Blanc.V4.Usdc.ProxyWindows

namespace V2

open Blanc.Lift.Usdc.UpgraderV2 (code codeTrie)

/-- The V2 upgrader's decoder through its byte trie. -/
def decT : Nat → Option Op := getOpT 14 codeTrie.bytes

theorem decT_apply (pc : Nat) : decT pc = code.getOp pc := getOpT_eq codeTrie pc

theorem code_noStack :
    startsAll (fun b _ => b != 0xE6 && b != 0xE7 && b != 0xE8) (starts code.data.toList 0)
      code.data.toList = true := by
  decide +kernel

theorem code_scan : opStarts code = starts code.data.toList 0 := by
  decide +kernel

/-- **The V2 upgrader's code is start-closed.** -/
theorem code_startClosed : StartClosed code := ⟨code_noStack, code_scan⟩

/-- The SSTORE's position. -/
def sstorePc : Nat := 0x23b5

/-- The undefined byte `0xfe` (`INVALID`) that ends the runtime; the revert strings and metadata follow it. -/
def codeEnd : Nat := 0x2468

theorem code_end : code.getOp codeEnd = none := by
  rw [← decT_apply]; decide +kernel

theorem code_bound :
    startsAllAt (boundAt codeEnd) 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

theorem code_keepAt :
    startsAllAt (Walk.keepAt decT codeEnd sstorePc) 0 (starts code.data.toList 0)
      code.data.toList = true := by
  decide +kernel

/-! ### The `SSTORE`'s key, read backwards -/

/-- The straight-line predecessors on the way to the `SSTORE` (`Ownable._setOwner`'s body, after
its `JUMPDEST` at `0x2370`). -/
def keyTable : List (Nat × Nat) :=
  [(0x23b5, 0x23b4), (0x23b4, 0x23b3), (0x23b3, 0x23b2), (0x23b2, 0x23b1), (0x23b1, 0x23b0),
   (0x23b0, 0x23af), (0x23af, 0x23ae), (0x23ae, 0x23ad), (0x23ad, 0x23ac), (0x23ac, 0x2397),
   (0x2397, 0x2396), (0x2396, 0x2375), (0x2375, 0x2374), (0x2374, 0x2373), (0x2373, 0x2371)]

theorem code_keyTable :
    startsAllAt (tablePredecessorAt keyTable) 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

/-- The key's read back, from the `PUSH1 0` at `0x2371` to the `SSTORE`. -/
theorem code_keyPath :
    Walk.KeyPath decT code keyTable 0x2371 0x2373 0x2374 0x2375 0x2396 0x2397 0x23ac
      0x23ad 0x23ae 0x23af 0x23b0 0x23b1 0x23b2 0x23b3 0x23b4 sstorePc := by
  decide +kernel

/-- **`UpgraderKeeps` for the V2 upgrader.** -/
theorem upgraderV2_keeps : UpgraderKeeps code :=
  Walk.keeps decT_apply code_startClosed code_end code_bound code_keepAt code_keyTable code_keyPath

end V2

end Blanc.V4.Usdc.UpgraderConduct
