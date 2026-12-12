import Blanc.Composition.Uniswap.V4.Usdc.UpgraderWalkCommon
import Blanc.Lift.Usdc.UpgraderV2_2.CheckTrie

/-! # An upgrader's conduct toward USDC, and what it keeps of its own storage

The window argument (`Blanc.V4.Usdc.ProxyWindows`) needs, of each window's upgrader, that no call
it makes into USDC writes either proxy slot except to the window's next implementation and back to
`usdcAdmin`. The proxy stores only on the admin's path, under `upgradeTo`, `upgradeToAndCall` or
`changeAdmin`, the call's address argument (`ProxyWalk.Guard`). So the conduct is stated per call
on the upgrader frame's own spine, relative to the upgrader's storage **at the call**: the
upgrader's `upgradeTo` argument is its slot 2 (`_implementation`), its `changeAdmin` argument its
slot 3 (`_newProxyAdmin`), and every other call into USDC carries none of the three writing
selectors. The values of slots 2 and 3 are a reader premise of the window, kept through the window
by `UpgraderKeeps`: the upgrader's code stores only to slot 0 (`Ownable._owner`) and runs no
foreign code in its account.

The three historical upgraders (V2, V2.1, V2.2) share this shape (Circle's `AbstractV2Upgrader`:
slot 1 `_proxy`, slot 2 `_implementation`, slot 3 `_newProxyAdmin`).

* `upgraderV2_2_keeps`: `ProxyWindows.UpgraderKeeps` for the V2.2 upgrader's runtime
  (`Blanc.Lift.Usdc.UpgraderV2_2.code`), in every run of a frame entered at pc `0` (finished,
  reverted, halted or faulted): a census of the instruction starts (no `DELEGATECALL` or
  `CALLCODE`, one `SSTORE`, at `0x2cc2`), and a backward read of the fifteen straight-line
  instructions before that `SSTORE` to the `PUSH1 0` its key comes from. The census holds only up
  to the `0xfe` that ends the runtime (the revert strings after it hold `0x55` bytes at instruction
  starts); `spine_bound` keeps every spine node at or below it. The argument is
  `UpgraderWalkCommon`'s `Walk.keeps`, shared with the V2 and V2.1 upgraders; this file supplies
  the V2.2 code facts.

`ProxyWindows.UpgraderConduct` (and the self-destruct ordering) is not proved here yet.
-/

namespace Blanc.V4.Usdc.UpgraderConduct

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline Blanc.V4.Usdc.ProxyWalk
  Blanc.V4.Usdc.ProxyWindows

/-! ## The V2.2 upgrader: the code facts -/

section V2_2

open Blanc.Lift.Usdc.UpgraderV2_2 (code codeTrie)

/-- The V2.2 upgrader's decoder through its byte trie. -/
def decT : Nat → Option Op := getOpT 14 codeTrie.bytes

theorem decT_apply (pc : Nat) : decT pc = code.getOp pc := getOpT_eq codeTrie pc

theorem code_noStack :
    startsAll (fun b _ => b != 0xE6 && b != 0xE7 && b != 0xE8) (starts code.data.toList 0)
      code.data.toList = true := by
  decide +kernel

theorem code_scan : opStarts code = starts code.data.toList 0 := by
  decide +kernel

/-- **The V2.2 upgrader's code is start-closed.** -/
theorem code_startClosed : StartClosed code := ⟨code_noStack, code_scan⟩

/-- The SSTORE's position. -/
def sstorePc : Nat := 0x2cc2

/-- The undefined byte `0xfe` (`INVALID`) that ends the runtime; the revert strings and metadata follow it. -/
def codeEnd : Nat := 0x2d27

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
its `JUMPDEST` at `0x2c7d`). -/
def keyTable : List (Nat × Nat) :=
  [(0x2cc2, 0x2cc1), (0x2cc1, 0x2cc0), (0x2cc0, 0x2cbf), (0x2cbf, 0x2cbe), (0x2cbe, 0x2cbd),
   (0x2cbd, 0x2cbc), (0x2cbc, 0x2cbb), (0x2cbb, 0x2cba), (0x2cba, 0x2cb9), (0x2cb9, 0x2ca4),
   (0x2ca4, 0x2ca3), (0x2ca3, 0x2c82), (0x2c82, 0x2c81), (0x2c81, 0x2c80), (0x2c80, 0x2c7e)]

theorem code_keyTable :
    startsAllAt (tablePredecessorAt keyTable) 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

/-- The key's read back, from the `PUSH1 0` at `0x2c7e` to the `SSTORE`. -/
theorem code_keyPath :
    Walk.KeyPath decT code keyTable 0x2c7e 0x2c80 0x2c81 0x2c82 0x2ca3 0x2ca4 0x2cb9
      0x2cba 0x2cbb 0x2cbc 0x2cbd 0x2cbe 0x2cbf 0x2cc0 0x2cc1 sstorePc := by
  decide +kernel

/-- **`UpgraderKeeps` for the V2.2 upgrader.** -/
theorem upgraderV2_2_keeps : UpgraderKeeps code :=
  Walk.keeps decT_apply code_startClosed code_end code_bound code_keepAt code_keyTable code_keyPath

end V2_2

end Blanc.V4.Usdc.UpgraderConduct
