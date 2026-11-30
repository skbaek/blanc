import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapAllocatorIn0
import Blanc.Lift.UniswapV4.PoolManager.HookOriginIn0

/-! # Additional hook-packet jump-in and allocator censuses, batches 0–2 -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- At an allocator call, the `0x12aa` return word is passed only by `0x12a9`, `0x138f`, or `0x1f61`. -/
def allocator12aaOriginOk (pc : Nat) (stack : List AVal) : Bool :=
  if packetAllocatorSites.contains pc then
    match (stack[3]? : Option AVal) with
    | some (AVal.const address) =>
        address.toNat != 0x12aa || pc == 0x12a9 || pc == 0x138f || pc == 0x1f61
    | _ => false
  else true

/-- Combined `jumpIn` and `allocator12aa` censuses for the remaining hook-builder sites. -/
def hookPacketOriginIn (pc : Nat) (a : List AVal) : Bool :=
  jumpInAt decT 0x3b7e [0x3b76] pc a &&
  jumpInAt decT 0x3e40 [0x3db7] pc a &&
  jumpInAt decT 0x38a2 [0x3898] pc a &&
  jumpInAt decT 0x3953 [0x394a] pc a &&
  jumpInAt decT 0x12ef [0x12e8] pc a &&
  jumpInAt decT 0x1203 [0x11fc] pc a &&
  jumpInAt decT 0x1f7f [0x1f78] pc a &&
  jumpInAt decT 0x28a5 [0x289e] pc a &&
  jumpInAt decT 0x2951 [0x294a] pc a &&
  jumpInAtM decT 0x3c4c [0x3c4b] [] false pc a &&
  retModeOkAt cert decT 0x3c4c [] pc a &&
  jumpInAtM decT 0x3ee1 [0x3c4b] [] false pc a &&
  retModeOkAt cert decT 0x3ee1 [] pc a &&
  jumpInAtM decT 0x3efc [] [0x2e6e] false pc a &&
  retModeOkAt cert decT 0x3efc [0x2e2e] pc a &&
  jumpInAtM decT 0x391b [] [0x2e6e] false pc a &&
  retModeOkAt cert decT 0x391b [0x2e2e] pc a &&
  jumpInAtM decT 0x39a0 [] [0x2e6e] false pc a &&
  retModeOkAt cert decT 0x39a0 [0x2e2e] pc a &&
  allocator12aaOriginOk pc a

theorem packetOrigin_b0 :
    scanClosedOnB cert hookPacketOriginIn allEntries (List.range' 0 19) = true := by
  decide +kernel

theorem packetOrigin_b1 :
    scanClosedOnB cert hookPacketOriginIn allEntries (List.range' 19 48) = true := by
  decide +kernel

theorem packetOrigin_b2 :
    scanClosedOnB cert hookPacketOriginIn allEntries (List.range' 67 18) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
