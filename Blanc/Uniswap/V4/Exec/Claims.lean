import Blanc.Uniswap.V4.Exec.Cases

/-!
# Item 3 with claim tokens: the solvency inequality when ERC-6909 claims are outstanding

A pool with one position takes a swap; then a session mints claim tokens of both currencies to
the router (paying for them in the same session: `mint`, then `settle` with value, and `sync`,
`transfer`, `settle`), a swap, a session burns part of them (`burn`, `take`), and the position is
removed. After each step, on each currency: the manager's balance against every position's
`claim`, the protocol's accrued fees and the claim balance (`claimBalance`, the layout's reader of
`balanceOf[h][id]`), with the slack; and the claim balance against the minted and burned amounts.
-/

namespace Blanc.V4.Exec

open Jaune Blanc.V4 Blanc.Chain Blanc.CL

def callMint (dst : Address) (id amount : Nat) : Bytes :=
  sel4 "mint(address,uint256,uint256)" ++ a32 dst ++ w32 id ++ w32 amount
def callBurn (src : Address) (id amount : Nat) : Bytes :=
  sel4 "burn(address,uint256,uint256)" ++ a32 src ++ w32 id ++ w32 amount

def keyC : PoolKey := ⟨0, token, 3000, tickIx 60, 0⟩
def posC : Pos := ⟨keyC, router, tickIx (-600), tickIx 600, 0⟩

def mintEther : Nat := 3 * 10 ^ 15
def mintToken : Nat := 5 * 10 ^ 15
def burnToken : Nat := 2 * 10 ^ 15

/-- A settled session of hand-settled calls (no dry run): the world it leaves. -/
def plainSession (w : World) (ops : List Op) : Except String World :=
  match runCall w sender router 0 (callUnlock (script ops false)) with
  | .success _ _ post _ =>
    if tload manager post unlockedSlot = 0 ∧ deltaCount post = 0 then .ok post
    else .error "session left the manager unlocked or a delta open"
  | .revert out _ => .error s!"reverted {Bytes.toHex out}"
  | .halt r => .error r
  | .fault r => .error r

def solvRows (w : World) (tag : String) : List Row :=
  [0, 1].map fun (i : Fin 2) =>
    let c := currencies keyC i
    let owed := owedToPosition w c posC + protocolFeesAccrued w c + claimBalance w c router
    row s!"{tag}: solvent on side {i.val} (balance - claims - protocol fees - claim tokens = {(balanceOf w c : Int) - owed})"
      (decide (owed ≤ balanceOf w c)) true

#eval show IO Unit from do
  let fail (s : String) : IO World := throw (IO.userError s)
  let mut w := caseWorld
  let mut rows : List Row := []
  for a in [Act.init Q, .modify (-600) 600 (10 ^ 18) 0, .swap true (-(10 ^ 15)) (P (-300))] do
    match runAct keyC w a with
    | .ok _ post _ => w := nextTx post
    | _ => w ← fail s!"{a.describe} failed"
    rows := rows ++ solvRows w a.describe
  -- mint both currencies' claims to the router, paying in the same session
  let mintOps : List Op :=
    [mgr (callMint router (currencyId 0) mintEther), mgr (callMint router (currencyId token) mintToken),
     { target := manager, value := mintEther, data := callSettle },
     mgr (callSync token), { target := token, data := callTransfer manager mintToken }, mgr callSettle]
  w ← match plainSession w mintOps with | .ok p => pure (nextTx p) | .error e => fail e
  rows := rows ++ [row "claim balance (ether) after mint" (claimBalance w 0 router) mintEther,
    row "claim balance (token) after mint" (claimBalance w token router) mintToken] ++ solvRows w "mint"
  match runAct keyC w (.swap false (-(2 * 10 ^ 15)) (P 300)) with
  | .ok _ post _ => w := nextTx post
  | _ => w ← fail "swap after mint failed"
  rows := rows ++ solvRows w "swap after mint"
  let burnOps : List Op :=
    [mgr (callBurn router (currencyId token) burnToken), mgr (callTake token router burnToken)]
  w ← match plainSession w burnOps with | .ok p => pure (nextTx p) | .error e => fail e
  rows := rows ++ [row "claim balance (token) after burn" (claimBalance w token router)
    (mintToken - burnToken)] ++ solvRows w "burn"
  match runAct keyC w (.modify (-600) 600 (-(10 ^ 18)) 0) with
  | .ok _ post _ => w := nextTx post
  | _ => w ← fail "removal failed"
  rows := rows ++ solvRows w "removal" ++
    [row "after removal, ether balance = ether claims + protocol fees + slack ≥ 0"
      (decide (claimBalance w 0 router ≤ balanceOf w 0)) true]
  report "solvency with claim tokens" rows

end Blanc.V4.Exec
