import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn0

/-!
# Who returns to the `unlockCallback` site, and who calls its encoder

`unlock` (`0x22e0`..`0x234b`) lays out `unlockCallback(bytes)`'s selector at the free pointer, calls
the shared ABI encoder (`0x306c`, return address `0x2345` pushed at `0x22e0`, the `JUMP` at
`0x2344`), and on its return (`0x2345`) makes the `CALL` at `0x234b`. Two jump-ins name the way
back from the `CALL` (`unlockIn`, decided per entry of the certificate, in the mode of the return
address `ρ.toNat = 0x2345`, `jumpInAtM`, `Blanc/Lift/SpineJumpIn.lean`):

* at `0x2345`, a jump from the encoder's return (`0x30a9`) only: it is a return address, so it
  fails `noRetTo`; a jump to the return address is a jump to `0x2345` only in mode `true`, whose
  closure is the encoder's entry (`retModeOk`: the only `JUMP` with the constant `0x2345` below
  its top is the call at `0x2344`);
* at `0x306c`, a jump from one of the encoder's six callers (`jumpInAt`), whose return address
  (the word below the encoder's four arguments) is `0x2345` only at `0x2344` (`encRetOk`: a
  constant other than `0x2345`, or the caller's own return address in mode `false`).

This file holds the census and its first batches; `UnlockIn1`..`3` hold the rest, `UnlockIn`
assembles them.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- The encoder's six callers (their `JUMP`s). -/
def encSites : List Nat := [0x2344, 0x364e, 0x3784, 0x385a, 0x3c5f, 0x3efb]

/-- At an encoder caller, the return address it passes (the frame's fifth word) is `0x2345` only
at `0x2344`; a caller's own return address is passed only in mode `false`. -/
def encRetOk (m : Bool) (pc : Nat) (a : List AVal) : Bool :=
  !encSites.contains pc ||
    match (a[4]? : Option AVal) with
    | some (.const r) => r.toNat != 0x2345 || pc == 0x2344
    | some .ret => !m
    | _ => false

/-- **The unlock census**, in mode `m` (`ρ.toNat = 0x2345`). -/
def unlockIn (m : Bool) (pc : Nat) (a : List AVal) : Bool :=
  jumpInAtM decT 0x2345 [] [0x30a9] m pc a && jumpInAt decT 0x306c encSites pc a &&
    encRetOk m pc a && retModeOk decT 0x2345 [0x306c] pc a

theorem unlockIn_b0 :
    scanClosedOnB cert (unlockIn false) allEntries (List.range' 0 19) = true := by
  decide +kernel

theorem unlockIn_b1 :
    scanClosedOnB cert (unlockIn false) allEntries (List.range' 19 48) = true := by
  decide +kernel

theorem unlockIn_b2 :
    scanClosedOnB cert (unlockIn false) allEntries (List.range' 67 18) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
