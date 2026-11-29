import Blanc.Lift.SpineJumpIn
import Blanc.Lift.UniswapV4.PoolManager.HookCallOrigin
import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn0

/-! # Hook origin censuses (`0x38ef`, `0x1f36`, and call-path `jumpIn` sites), batches 0–2 -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- The four `callNext` sites whose return address is `0x38ef` (`c44` and `c198`). -/
def origin38efSites : List (Nat × Nat) :=
  [(0x3c5f, 44), (0x3efb, 44), (0x38ee, 198), (0x399f, 198)]

/-- The four `callNext` sites whose return address is `0x1f36` (`c171` and `c137`). -/
def origin1f36Sites : List (Nat × Nat) :=
  [(0x1f35, 171), (0x1fc0, 171), (0x28e5, 137), (0x2993, 137)]

/-- Combined `jumpIn` predecessor checks for the hook-origin path:
- `0x459f`, `0x3b44`, `0x3d81`, `0x385b`: immediate-push call targets (`jumpInAt`).
- `0x12aa`: return address of the packet allocator `138` (`0x2e2e`, returning at `0x2e6e`),
  checked mode-indexed via `jumpInAtM` + `retModeOkAt` (`tpcs = [0x2e2e]`).
- `0x128d`, `0x137a`, `0x3c16`: goto targets pushed before argument setup (so they appear below
  `.const` tops on the stack and fail `noRetTo` in `jumpInAt`), checked via `jumpInAtM false` +
  `retModeOkAt` with empty `tpcs` and `retSites`. -/
def hookOriginJumpIn (pc : Nat) (a : List AVal) : Bool :=
  jumpInAt decT 0x459f [0x3f07, 0x3926, 0x39ab] pc a &&
  jumpInAt decT 0x3b44 [0x064d] pc a &&
  jumpInAt decT 0x3d81 [0x078e] pc a &&
  jumpInAt decT 0x385b [0x184d] pc a &&
  jumpInAtM decT 0x12aa [] [0x2e6e] false pc a &&
  retModeOkAt cert decT 0x12aa [0x2e2e] pc a &&
  jumpInAtM decT 0x128d [0x128c] [] false pc a &&
  retModeOkAt cert decT 0x128d [] pc a &&
  jumpInAtM decT 0x137a [0x1379] [] false pc a &&
  retModeOkAt cert decT 0x137a [] pc a &&
  jumpInAtM decT 0x3c16 [0x3c15, 0x3ee0] [] false pc a &&
  retModeOkAt cert decT 0x3c16 [] pc a

theorem origin38ef_b0 :
    callOriginClosedOnB cert 0x38ef origin38efSites allEntries (List.range' 0 19) = true := by
  decide +kernel

theorem origin38ef_b1 :
    callOriginClosedOnB cert 0x38ef origin38efSites allEntries (List.range' 19 48) = true := by
  decide +kernel

theorem origin38ef_b2 :
    callOriginClosedOnB cert 0x38ef origin38efSites allEntries (List.range' 67 18) = true := by
  decide +kernel

theorem origin1f36_b0 :
    callOriginClosedOnB cert 0x1f36 origin1f36Sites allEntries (List.range' 0 19) = true := by
  decide +kernel

theorem origin1f36_b1 :
    callOriginClosedOnB cert 0x1f36 origin1f36Sites allEntries (List.range' 19 48) = true := by
  decide +kernel

theorem origin1f36_b2 :
    callOriginClosedOnB cert 0x1f36 origin1f36Sites allEntries (List.range' 67 18) = true := by
  decide +kernel

theorem originJump_b0 :
    scanClosedOnB cert hookOriginJumpIn allEntries (List.range' 0 19) = true := by
  decide +kernel

theorem originJump_b1 :
    scanClosedOnB cert hookOriginJumpIn allEntries (List.range' 19 48) = true := by
  decide +kernel

theorem originJump_b2 :
    scanClosedOnB cert hookOriginJumpIn allEntries (List.range' 67 18) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
