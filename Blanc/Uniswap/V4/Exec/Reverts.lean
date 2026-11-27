import Blanc.Uniswap.V4.Exec.HookCases

/-!
# Item 4 of the second run: the reverts and the ledger entry points not driven before

* The `int128` reverts of a liquidity change, in lockstep with the model (`runCase`): a principal
  of `2^127` or more (`modifyLiquidityDelta`'s `toInt128`), uncollected fees of `2^127` or more
  (`feeDelta`), and principal and fees each below `2^127` whose sum is not (the manager's
  `BalanceDelta` addition, the model's `addDelta128`); then `CannotUpdateEmptyPosition` and
  `TickMisaligned`. Each revert must be the model's too, and the pool's later behaviour agrees.
* The ledger (`runHCase`, the router as protocol-fee controller): `collectProtocolFees` with the
  currency synced (reverts) and without (all of both currencies), `clear` of the exact credit and
  of one less (reverts), `settleFor` paid by another account, `take` of zero.
-/

namespace Blanc.V4.Exec

open Jaune Blanc.V4 Blanc.Chain Blanc.CL

def caseOverflowPrincipal : Case := ⟨"int128 principal", key60, [
  .init (P (-880000)), .modify (-887220) 887220 (Model.maxLiquidityPerTick 60) 0,
  .modify (-887220) 887220 (10 ^ 18) 0, .modify (-887220) 887220 (-(10 ^ 18)) 0]⟩

def caseOverflowFees : Case := ⟨"int128 fees", key60, [
  .init Q, .modify (-60) 60 1 0, .donate (2 ^ 127 - 1) 0, .donate (2 ^ 127 - 1) 0,
  .modify (-60) 60 0 0, .modify (-60) 60 (-1) 0,
  .donate (2 ^ 127 - 1) 0, .modify (-60) 60 0 0, .modify (-60) 60 (-1) 0]⟩

def caseOverflowSum : Case := ⟨"int128 sum of principal and fees", key60, [
  .init Q, .modify (-60) 60 (2 ^ 64) 0, .donate (2 ^ 127 - 1) 0,
  .modify (-60) 60 (-(2 ^ 64)) 0, .modify (-60) 60 0 0, .modify (-60) 60 (-(2 ^ 64)) 0]⟩

def caseEmptyMisaligned : Case := ⟨"empty position, misaligned ticks", key60, [
  .init Q, .modify (-60) 60 0 0, .modify (-61) 60 1000 0, .modify (-60) 61 1000 0,
  .modify (-60) 60 1000 0, .modify (-60) 60 0 7, .modify (-60) 60 (-1000) 0]⟩

def callCollect (dst c : Address) (amount : Nat) : Bytes :=
  sel4 "collectProtocolFees(address,address,uint256)" ++ a32 dst ++ a32 c ++ w32 amount
def callClear (c : Address) (amount : Nat) : Bytes := sel4 "clear(address,uint256)" ++ a32 c ++ w32 amount
def callSettleFor (dst : Address) : Bytes := sel4 "settleFor(address)" ++ a32 dst

def hL : Address := hookAt 0
def kL : PoolKey := key60

/-- The credit an exact-input `0 → 1` swap of `10^15` gives the router on the token side, from
the specification on the world before. -/
def swapCredit (w : World) : Nat :=
  match swap (poolView w kL) ⟨-(10 ^ 15), true, P (-300), 0⟩ with
  | .ok r => r.delta.2.toNat
  | _ => 0

def clearSession (w : World) (off : Nat) : HSession :=
  let x := swapCredit w
  if off = 0 then
    { name := s!"swap, then clear the exact token credit {x}", steps := [.pool kL router (.swap true (-(10 ^ 15)) (P (-300)) 0), .ledger token (-(x : Int))],
      ops := [mgr (callSwap kL true (-(10 ^ 15)) (P (-300))), mgr (callClear token x)] }
  else
    { name := s!"swap, then clear one less than the credit", steps := [], expectRevert := true,
      ops := [mgr (callSwap kL true (-(10 ^ 15)) (P (-300))), mgr (callClear token (x - off))] }

def settleForSession (w : World) : HSession :=
  let e := principalUp 0 (10 ^ 17) (-600) 600 (sqrtPrice w kL) (tick w kL)
  { name := s!"add; the hook pays the router's ether ({e}) with settleFor",
    ops := [mgr (callModify kL (-600) 600 (10 ^ 17) 1),
      { target := hL, data := script [{ target := manager, value := e, data := callSettleFor router }] false }],
    steps := [.pool kL router (.modify (-600) 600 (10 ^ 17) 1), .ledger 0 (e : Int)],
    hookPosted := some (0, 0),
    extra := fun _ post _ => [row "the router's ether delta was settled by the hook" (delta post router 0) 0] }

def collectRows (w post : World) (rets : List Bytes) : List Row :=
  [row "collect (token) returns what was accrued" (wordAt rets[0]! 0) (protocolFeesAccrued w token),
   row "collect (ether) returns what was accrued" (wordAt rets[1]! 0) (protocolFeesAccrued w 0),
   row "accrued fees are zero after" (protocolFeesAccrued post token, protocolFeesAccrued post 0) (0, 0),
   row "the router received them (token)" (tokenOf post router - tokenOf w router) (protocolFeesAccrued w token)]

def caseLedger : HCase := ⟨"ledger entry points", hL, [
  sess "initialize; the router (controller) sets a protocol fee of 1000/1000"
    [mgr (callInitialize kL Q), mgr (callSetProtocolFee kL (1000 + 1000 * 4096))]
    [.pool kL router (.init Q), .pool kL router (.protocolFee (1000 + 1000 * 4096))],
  sess "add" [mgr (callModify kL (-600) 600 (10 ^ 18) 0)] [.pool kL router (.modify (-600) 600 (10 ^ 18) 0)],
  sess "swap 0→1" [mgr (callSwap kL true (-(10 ^ 15)) (P (-300)))] [.pool kL router (.swap true (-(10 ^ 15)) (P (-300)) 0)],
  sess "swap 1→0" [mgr (callSwap kL false (-(10 ^ 15)) (P 300))] [.pool kL router (.swap false (-(10 ^ 15)) (P 300) 0)],
  { sess "collectProtocolFees with the token synced" [mgr (callSync token), mgr (callCollect router token 0)] [] with
    expectRevert := true },
  { sess "collectProtocolFees, all of both" [mgr (callCollect router token 0), mgr (callCollect router 0 0)] [] with
    extra := collectRows },
  { sess "clear" [] [] with dyn := some (clearSession · 0) },
  { sess "clear, wrong amount" [] [] with dyn := some (clearSession · 1) },
  { sess "settleFor" [] [] with dyn := some settleForSession },
  { sess "take of zero, both currencies" [mgr (callTake token router 0), mgr (callTake 0 router 0)] [] with
    extra := fun w post _ => [row "balances unchanged" (tokenOf post router, etherOf post router) (tokenOf w router, etherOf w router)] },
  sess "remove the router's positions" [mgr (callModify kL (-600) 600 (-(10 ^ 18)) 0), mgr (callModify kL (-600) 600 (-(10 ^ 17)) 1)]
    [.pool kL router (.modify (-600) 600 (-(10 ^ 18)) 0), .pool kL router (.modify (-600) 600 (-(10 ^ 17)) 1)]], true⟩

-- The revert selectors seen, named (each the selector of the error's signature).
#guard selector "SafeCastOverflow()" = 0x93dafdf1
#guard selector "CannotUpdateEmptyPosition()" = 0xaefeb924
#guard selector "TickMisaligned(int24,int24)" = 0xd4d8f3e6
#guard selector "ProtocolFeeCurrencySynced()" = 0xc79e5948
#guard selector "MustClearExactPositiveDelta()" = 0xbda73abf
#guard selector "TickLiquidityOverflow(int24)" = 0xb8e3c385
#guard selector "InvalidFeeForExactOut()" = 0x96206246
#guard selector "NoLiquidityToReceiveFees()" = 0xa74f97ab

#eval show IO Unit from do
  for c in [caseOverflowPrincipal, caseOverflowFees, caseOverflowSum, caseEmptyMisaligned] do
    let _ ← runCase c (verbose := true)
  runHCase caseLedger

end Blanc.V4.Exec
