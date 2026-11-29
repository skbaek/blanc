import Blanc.Lift.SpineJumpIn
import Blanc.Lift.UniswapV4.PoolManager.UnknownSelectorQuiet

/-!
# Who jumps into `CurrencyLibrary.transfer`'s ERC-20 branch

The ERC-20 branch of `CurrencyLibrary.transfer` starts at the `JUMPDEST` `0x32ea`; the `JUMPI` at
`0x3218` (`PUSH2 0x32ea JUMPI` on `token & mask160`) is its only way in. `transferIn_closed` (in `TransferBranchIn`):
every entry of the certificate scans in the jump-in census at `0x32ea` with the single site
`0x3218` (`Blanc/Lift/SpineJumpIn.lean`), checked in the twelve batches of the certificate check,
one kernel decision each. `transferBranch_pred`: in every run of a manager frame, a node at `0x32ea`
follows the `JUMPI` at `0x3218` with a nonzero condition.

This file holds the census and its first batches; `TransferBranchIn1`..`3` hold the rest (the
census is split so each module's kernel decisions stay short).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- Every entry of the certificate. -/
def allEntries : List Nat := List.range 238

/-- The census at `0x32ea`. -/
abbrev transferIn (pc : Nat) (a : List AVal) : Bool := jumpInAt decT 0x32ea [0x3218] pc a

theorem transferIn_b0 :
    scanClosedOnB cert transferIn allEntries (List.range' 0 19) = true := by
  decide +kernel

theorem transferIn_b1 :
    scanClosedOnB cert transferIn allEntries (List.range' 19 48) = true := by
  decide +kernel

theorem transferIn_b2 :
    scanClosedOnB cert transferIn allEntries (List.range' 67 18) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
