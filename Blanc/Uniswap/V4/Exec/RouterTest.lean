import Blanc.Uniswap.V4.Exec.Harness

/-!
# The router and the token, tested alone

Before the manager is involved: the token's `balanceOf` and `transfer` (including a refused
overdraft), and the router's callback mode, entered directly by a message whose caller is the
manager's address (`unlockCallback(bytes)` with a script of token calls): the buffer it returns,
the dry-run record that reverts with the buffer, and a failing call whose revert data it bubbles.
-/

namespace Blanc.V4.Exec

open Jaune Blanc.V4 Blanc.Chain

/-- `unlockCallback(bytes)` with a script, as the manager sends it. -/
def callCallback (data : Bytes) : Bytes :=
  sel4 "unlockCallback(bytes)" ++ w32 0x20 ++ w32 data.length ++ pad32 data

def tokenOps : List Op :=
  [{ target := token, data := callBalanceOf router },
   { target := token, data := callTransfer sender 5 },
   { target := token, data := callBalanceOf sender }]

#eval show IO Unit from do
  let w := initWorld
  -- the token alone
  let rows₁ : List Row ← match runCall w router token 0 (callTransfer sender 7) with
    | .success out _ w' _ => pure [
        row "transfer returns true" (wordAt out 0) 1,
        row "sender balance" (tokenOf w' sender) 7,
        row "router balance" (tokenOf w' router) (routerFunds - 7)]
    | _ => throw (IO.userError "transfer failed")
  let rows₂ : List Row := match runCall w sender token 0 (callTransfer router 1) with
    | .revert out _ => [row "overdraft reverts, empty data" out.length 0]
    | _ => [row "overdraft reverts" "no" "yes"]
  -- the router's callback mode
  let rows₃ : List Row ← match runCall w manager router 0 (callCallback (script tokenOps false)) with
    | .success out gas w' _ =>
      let rets := returnsOfOutput out
      pure [row "callback returns three returndatas" rets.length 3,
        row "first: router balance" (rets.map (wordAt · 0)) [routerFunds, 1, 5],
        row "sender holds 5" (tokenOf w' sender) 5,
        row "gas below 200k" (decide (gas < 200000)) true]
    | .revert out _ => throw (IO.userError s!"callback reverted {Bytes.toHex out}")
    | _ => throw (IO.userError "callback failed")
  let rows₄ : List Row := match runCall w manager router 0 (callCallback (script tokenOps true)) with
    | .revert out _ => [row "dry run reverts with the buffer" ((splitBuffer 10 out).map (wordAt · 0))
        [routerFunds, 1, 5]]
    | _ => [row "dry run reverts" "no" "yes"]
  let bad : List Op := [{ target := token, data := callTransfer sender (routerFunds + 1) }]
  let rows₅ : List Row := match runCall w manager router 0 (callCallback (script bad false)) with
    | .revert out _ => [row "a failing call's revert bubbles (empty data)" out.length 0]
    | _ => [row "a failing call reverts" "no" "yes"]
  -- a native transfer from the manager (empty calldata) is accepted
  let rows₆ : List Row := match runCall w manager router 0 [] with
    | .success out _ _ _ => [row "empty call from the manager returns the empty buffer" (wordAt out 32) 0]
    | _ => [row "empty call accepted" "no" "yes"]
  report "router and token alone" (rows₁ ++ rows₂ ++ rows₃ ++ rows₄ ++ rows₅ ++ rows₆)

end Blanc.V4.Exec
