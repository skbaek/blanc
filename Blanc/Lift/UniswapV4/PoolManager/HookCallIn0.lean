import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn0

/-! # Hook helper predecessor census, batches 0–2 -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- The three `JUMP` instructions that enter the shared hook helper at `0x3f25`. -/
def hookHelperSites : List Nat := [0x12ae, 0x3c65, 0x45a8]

/-- Check the predecessor of an entry into the helper and exclude returns to that entry. -/
def hookIn (pc : Nat) (stack : List AVal) : Bool :=
  jumpInAt decT 0x3f25 hookHelperSites pc stack

theorem hookIn_b0 :
    scanClosedOnB cert hookIn allEntries (List.range' 0 19) = true := by
  decide +kernel

theorem hookIn_b1 :
    scanClosedOnB cert hookIn allEntries (List.range' 19 48) = true := by
  decide +kernel

theorem hookIn_b2 :
    scanClosedOnB cert hookIn allEntries (List.range' 67 18) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
