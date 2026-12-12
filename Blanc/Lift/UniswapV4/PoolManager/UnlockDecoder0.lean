import Blanc.Lift.UniswapV4.PoolManager.UnlockIn

/-! # The manager's unlock decoder and its first three certificate batches -/

namespace Blanc.Lift.UniswapV4.PoolManager.UnlockForward

open Jaune Blanc.Lift Blanc.Chain

/-! ## The decoder census: who returns to `0x22b9`, and who calls the `bytes` decoder -/

/-- The `bytes` decoder's four callers (their `JUMP`s). -/
def decSites : List Nat := [0x5cf, 0x1511, 0x22b8, 0x275b]

/-- At a decoder caller, the return address it passes (the frame's fourth word) is `0x22b9` only
at `0x22b8`; a caller's own return address is passed only in mode `false`. -/
def decRetOk (m : Bool) (pc : Nat) (a : List AVal) : Bool :=
  !decSites.contains pc ||
    match (a[3]? : Option AVal) with
    | some (.const r) => r.toNat != 0x22b9 || pc == 0x22b8
    | some .ret => !m
    | _ => false

/-- **The decoder census**, in mode `m` (`ρ.toNat = 0x22b9`). -/
def decIn (m : Bool) (pc : Nat) (a : List AVal) : Bool :=
  jumpInAtM decT 0x22b9 [] [0x2f7a] m pc a && jumpInAt decT 0x2f4d decSites pc a &&
    decRetOk m pc a && retModeOk decT 0x22b9 [0x2f4d] pc a

theorem decIn_b0 : scanClosedOnB cert (decIn false) allEntries (List.range' 0 19) = true := by
  decide +kernel

theorem decIn_b1 : scanClosedOnB cert (decIn false) allEntries (List.range' 19 48) = true := by
  decide +kernel

theorem decIn_b2 : scanClosedOnB cert (decIn false) allEntries (List.range' 67 18) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager.UnlockForward
