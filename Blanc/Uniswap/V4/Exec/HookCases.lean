import Blanc.Uniswap.V4.Exec.HookLockstep
import Blanc.Uniswap.V4.Exec.Cases

/-!
# Hooks on the deployed bytes: every callback, the return-delta flags, a dynamic fee, re-entry

Items 1 and 2 of the second run. Each session is settled and run in lockstep with the model
(`runHCase`); the solvency moments are checked on every session (item 3).
-/

namespace Blanc.V4.Exec

open Jaune Blanc.V4 Blanc.Chain Blanc.CL

/-- A `BalanceDelta` (or `BeforeSwapDelta`) word: the first part in the high 128 bits. -/
def bdWord (hi lo : Int) : Nat := wrapU 128 hi * 2 ^ 128 + wrapU 128 lo

def afterAddRet (a0 a1 : Int) : Bytes := selWord selAfterAdd ++ w32 (bdWord a0 a1)
def afterRemoveRet (a0 a1 : Int) : Bytes := selWord selAfterRemove ++ w32 (bdWord a0 a1)
def afterSwapRet (u : Int) : Bytes := selWord selAfterSwap ++ i32 u
def beforeSwapRet (spec unspec : Int) (fee : Nat) : Bytes :=
  selWord selBeforeSwap ++ w32 (bdWord spec unspec) ++ w32 fee

def sess (name : String) (ops : List Op) (steps : List MStep) : HSession := { name, ops, steps }

/-! ### H1: every callback, no delta flags -/

def hA : Address := hookAt 0x3ff0
def kA : PoolKey := ⟨0, token, 3000, tickIx 60, hA⟩

def caseH1 : HCase := ⟨"H1: all ten callbacks, no deltas", hA, [
  { sess "initialize" [mgr (callInitialize kA Q)] [.pool kA router (.init Q)] with
    counts := [(selBeforeInit, 1), (selAfterInit, 1)] },
  { sess "add" [mgr (callModify kA (-600) 600 (10 ^ 18) 0)] [.pool kA router (.modify (-600) 600 (10 ^ 18) 0)] with
    counts := [(selBeforeAdd, 1), (selAfterAdd, 1)], hookPosted := some (0, 0) },
  { sess "swap" [mgr (callSwap kA true (-(10 ^ 15)) (P (-300)))] [.pool kA router (.swap true (-(10 ^ 15)) (P (-300)) 0)] with
    counts := [(selBeforeSwap, 1), (selAfterSwap, 1)], hookPosted := some (0, 0) },
  { sess "donate" [mgr (callDonate kA 1000 1000)] [.pool kA router (.donate 1000 1000)] with
    counts := [(selBeforeDonate, 1), (selAfterDonate, 1)] },
  { sess "poke" [mgr (callModify kA (-600) 600 0 0)] [.pool kA router (.modify (-600) 600 0 0)] with
    counts := [(selBeforeRemove, 1), (selAfterRemove, 1), (selBeforeAdd, 0)] },
  { sess "remove half" [mgr (callModify kA (-600) 600 (-(5 * 10 ^ 17)) 0)]
      [.pool kA router (.modify (-600) 600 (-(5 * 10 ^ 17)) 0)] with
    counts := [(selBeforeRemove, 1), (selAfterRemove, 1)], hookPosted := some (0, 0) }], false⟩

/-! ### H2: the four return-delta flags -/

def hD : Address := hookAt (0x3ff0 + 0xf)
def kD : PoolKey := ⟨0, token, 3000, tickIx 60, hD⟩

def amtD : Int := (beforeSwapAmount (-(10 ^ 15)) (10 ^ 12)).getD 0

def caseH2 : HCase := ⟨"H2: hooks returning deltas", hD, [
  sess "initialize" [mgr (callInitialize kD Q)] [.pool kD router (.init Q)],
  { sess "add; afterAdd returns (-5, -7)" [mgr (callModify kD (-600) 600 (10 ^ 18) 0)]
      [.pool kD router (.modify (-600) 600 (10 ^ 18) 0)] with
    cfgs := [(selAfterAdd, 0, ⟨0, afterAddRet (-5) (-7), []⟩)], hookPosted := some (-5, -7) },
  { sess "exact-input swap; beforeSwap takes 10^12 of the input and 3, afterSwap 11 more"
      [mgr (callSwap kD true (-(10 ^ 15)) (P (-300)))]
      [.pool kD router (.swap true amtD (P (-300)) 0)] with
    cfgs := [(selBeforeSwap, 0, ⟨0, beforeSwapRet (10 ^ 12) 3 0, []⟩),
             (selAfterSwap, 0, ⟨0, afterSwapRet 11, []⟩)],
    hookPosted := some (10 ^ 12, 14) },
  { sess "exact-output swap; afterSwap returns 13"
      [mgr (callSwap kD false (10 ^ 14) (P 300))]
      [.pool kD router (.swap false (10 ^ 14) (P 300) 0)] with
    cfgs := [(selAfterSwap, 0, ⟨0, afterSwapRet 13, []⟩)], hookPosted := some (0, 13) },
  { sess "remove; afterRemove returns (3, 4)" [mgr (callModify kD (-600) 600 (-(5 * 10 ^ 17)) 0)]
      [.pool kD router (.modify (-600) 600 (-(5 * 10 ^ 17)) 0)] with
    cfgs := [(selAfterRemove, 0, ⟨0, afterRemoveRet 3 4, []⟩)], hookPosted := some (3, 4) },
  sess "donate" [mgr (callDonate kD 100 100)] [.pool kD router (.donate 100 100)]], false⟩

/-! ### H3: a dynamic-fee pool; beforeSwap changes the amount and overrides the fee -/

def hF : Address := hookAt (fBeforeSwap + fBeforeSwapDelta)
def kF : PoolKey := ⟨0, token, 0x800000, tickIx 60, hF⟩
def overrideF : Nat := 0x400000 + 5000

def caseH3 : HCase := ⟨"H3: dynamic fee, amount change and fee override", hF, [
  sess "initialize (dynamic fee: LP fee 0)" [mgr (callInitialize kF Q)] [.pool kF router (.init Q)],
  sess "add" [mgr (callModify kF (-600) 600 (10 ^ 18) 0)] [.pool kF router (.modify (-600) 600 (10 ^ 18) 0)],
  { sess "swap; beforeSwap: amount +10^12, fee override 5000"
      [mgr (callSwap kF true (-(10 ^ 15)) (P (-300)))]
      [.pool kF router (.swap true amtD (P (-300)) (beforeSwapFeeOverride kF.fee overrideF))] with
    cfgs := [(selBeforeSwap, 0, ⟨0, beforeSwapRet (10 ^ 12) 0 overrideF, []⟩)],
    hookPosted := some (10 ^ 12, 0) },
  { sess "swap with no override (the stored LP fee, 0)" [mgr (callSwap kF false (-(10 ^ 15)) (P 300))]
      [.pool kF router (.swap false (-(10 ^ 15)) (P 300) 0)] with hookPosted := some (0, 0) },
  { sess "an override without the flag is ignored" [mgr (callSwap kF true (-(10 ^ 14)) (P (-300)))]
      [.pool kF router (.swap true (-(10 ^ 14)) (P (-300)) (beforeSwapFeeOverride kF.fee 7000))] with
    cfgs := [(selBeforeSwap, 0, ⟨0, beforeSwapRet 0 0 7000, []⟩)] }], false⟩

/-! ### R: hooks that re-enter -/

def hR : Address := hookAt (fAfterAdd + fAfterSwap + fAfterRemove + fBeforeSwap)
def kR : PoolKey := ⟨0, token, 3000, tickIx 60, hR⟩
def kB : PoolKey := ⟨0, token, 500, tickIx 10, 0⟩

def hm (data : Bytes) : Op := { target := manager, data }

def caseR : HCase := ⟨"R: re-entering hooks", hR, [
  sess "initialize two pools (the second without a hook)" [mgr (callInitialize kR Q), mgr (callInitialize kB Q)]
    [.pool kR router (.init Q), .pool kB router (.init Q)],
  { sess "add; afterAdd swaps in the same pool" [mgr (callModify kR (-600) 600 (10 ^ 18) 0)]
      [.pool kR router (.modify (-600) 600 (10 ^ 18) 0), .pool kR hR (.swap true (-(10 ^ 14)) (P (-600)) 0)] with
    cfgs := [(selAfterAdd, 0, ⟨0, zeroResponse selAfterAdd, [hm (callSwap kR true (-(10 ^ 14)) (P (-600)))]⟩)],
    counts := [(selAfterAdd, 1), (selBeforeSwap, 0)] },
  { sess "swap; afterSwap donates here and adds liquidity in the other pool"
      [mgr (callSwap kR false (-(10 ^ 14)) (P 600))]
      [.pool kR router (.swap false (-(10 ^ 14)) (P 600) 0), .pool kR hR (.donate 100 100),
       .pool kB hR (.modify (-100) 100 (10 ^ 17) 0)] with
    cfgs := [(selAfterSwap, 0, ⟨0, zeroResponse selAfterSwap,
      [hm (callDonate kR 100 100), hm (callModify kB (-100) 100 (10 ^ 17) 0)]⟩)],
    counts := [(selBeforeSwap, 1), (selAfterSwap, 1)] },
  { sess "add; afterAdd takes, mints, burns and syncs" [mgr (callModify kR (-600) 600 (10 ^ 17) 1)]
      [.pool kR router (.modify (-600) 600 (10 ^ 17) 1), .ledger 0 (-(10 ^ 9)), .ledger token (-(10 ^ 10)),
       .ledger token (4 * 10 ^ 9)] with
    cfgs := [(selAfterAdd, 0, ⟨0, zeroResponse selAfterAdd,
      [hm (callTake 0 hR (10 ^ 9)), hm (sel4 "mint(address,uint256,uint256)" ++ a32 hR ++ w32 (currencyId token) ++ w32 (10 ^ 10)),
       hm (sel4 "burn(address,uint256,uint256)" ++ a32 hR ++ w32 (currencyId token) ++ w32 (4 * 10 ^ 9)),
       hm (callSync token)]⟩)],
    extra := fun _ post _ => [row "the hook's claim tokens" (claimBalance post token hR) (6 * 10 ^ 9)] },
  { sess "the hook is the caller: it adds and swaps (no callbacks to itself)"
      [hm (callModify kR (-120) 120 (10 ^ 17) 0), hm (callSwap kR true (-(10 ^ 13)) (P (-700)))]
      [.pool kR hR (.modify (-120) 120 (10 ^ 17) 0), .pool kR hR (.swap true (-(10 ^ 13)) (P (-700)) 0)] with
    hookCaller := true, counts := [(selAfterAdd, 0), (selBeforeSwap, 0), (selAfterSwap, 0)] },
  { sess "remove the router's positions" [mgr (callModify kR (-600) 600 (-(10 ^ 18)) 0),
      mgr (callModify kR (-600) 600 (-(10 ^ 17)) 1)]
      [.pool kR router (.modify (-600) 600 (-(10 ^ 18)) 0), .pool kR router (.modify (-600) 600 (-(10 ^ 17)) 1)] with
    counts := [(selAfterRemove, 2)] },
  { sess "the hook removes its positions in both pools"
      [hm (callModify kR (-120) 120 (-(10 ^ 17)) 0), hm (callModify kB (-100) 100 (-(10 ^ 17)) 0)]
      [.pool kR hR (.modify (-120) 120 (-(10 ^ 17)) 0), .pool kB hR (.modify (-100) 100 (-(10 ^ 17)) 0)] with
    hookCaller := true }], false⟩

#eval show IO Unit from do
  for c in [caseH1, caseH2, caseH3, caseR] do runHCase c

end Blanc.V4.Exec
