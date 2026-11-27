import Jaune.FrameRun.CallsHistory

/-!
# Reading one account's storage, and frames that run as it

Contract-neutral helpers over Jaune's worlds: the persistent and the transient word an account holds
at a slot, and whether a frame's storage account is a given address. They take the account's
address as a parameter (moved from the Uniswap v4 layout, where they named the PoolManager, goal
`blanc-uniswap-line-v1`, episode `mac-uni-param-20261128`).
-/

namespace Blanc.Chain

open Jaune

/-- Account `a`'s persistent word at slot `k` (the slot read modulo `2^256`, as `SLOAD` reads a
stack word). -/
def sload (a : Address) (w : World) (k : Nat) : Nat := ((w.state.get a).storage.get k.toU256).toNat

/-- Account `a`'s transient word at slot `k` (the slot read modulo `2^256`). -/
def tload (a : Address) (w : World) (k : Nat) : Nat :=
  ((w.transientStorage.getD a Storage.empty).get k.toU256).toNat

/-- A frame **runs as** `a`: its storage account (the recipient of its call context) is `a`. A
`DELEGATECALL` or `CALLCODE` into `a`'s code from another account does not run as `a`. -/
def RunsAs (a : Address) (ctx : CallContext) : Bool := ctx.recipient == a

end Blanc.Chain
