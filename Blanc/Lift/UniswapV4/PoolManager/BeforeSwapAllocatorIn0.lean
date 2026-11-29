import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn0

/-! # BeforeSwap allocator predecessor census -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- The deployed jumps into the shared packet allocator at `0x2e2e`. -/
def packetAllocatorSites : List Nat := [0x12a9, 0x138f, 0x1f61, 0x242a, 0x249d, 0x391a, 0x3b14]

/-- At an allocator call the third argument is the return word. The beforeSwap
return word is passed by the shared packet finalizer. -/
def packetAllocatorOriginOk (pc : Nat) (stack : List AVal) : Bool :=
  if packetAllocatorSites.contains pc then
    match (stack[3]? : Option AVal) with
    | some (AVal.const address) => address.toNat != 0x3c60 || pc == 0x391a
    | _ => false
  else true

/-- The beforeSwap return can be carried in the frame while it encodes the
packet. It becomes the allocator's return address when passed in its return slot. -/
def beforeSwapAllocatorIn (mode : Bool) (pc : Nat) (stack : List AVal) : Bool :=
  jumpInAtM decT 0x3c60 [] [0x2e6e] mode pc stack &&
    jumpInAt decT 0x2e2e packetAllocatorSites pc stack &&
    retModeOkAt cert decT 0x3c60 [0x2e2e] pc stack &&
    packetAllocatorOriginOk pc stack

theorem beforeSwapAllocator_b0 :
    scanClosedOnB cert (beforeSwapAllocatorIn false) allEntries (List.range' 0 19) = true := by
  decide +kernel

theorem beforeSwapAllocator_b1 :
    scanClosedOnB cert (beforeSwapAllocatorIn false) allEntries (List.range' 19 48) = true := by
  decide +kernel

theorem beforeSwapAllocator_b2 :
    scanClosedOnB cert (beforeSwapAllocatorIn false) allEntries (List.range' 67 18) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
