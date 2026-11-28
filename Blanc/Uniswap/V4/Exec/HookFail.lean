import Blanc.Uniswap.V4.Exec.Reverts

/-!
# Hook failure modes and the remaining moments (unit exec, third run)

* A hook that reverts in each of its ten callbacks: the whole session reverts with the manager's
  wrapped error, and nothing changes.
* Malformed responses: the wrong selector, a short `beforeSwap` response, an empty or a
  31-byte response (`InvalidHookResponse`); a 32-byte `afterSwap` response is accepted without
  the delta flag and refused with it.
* A delta returned without its return-delta flag: ignored, nothing posted to the hook.
* Re-entry from `beforeInitialize` (initialising another pool) and `afterInitialize` (adding
  liquidity to the new pool).
* `updateDynamicLPFee` by the hook (the model's `setLPFee`), by someone else, and above the cap.
* `unlock` while unlocked (`AlreadyUnlocked`).
* Reverted subframes inside successful sessions (through `swallowCode`, which forwards a call to
  the manager and succeeds whatever it did): while locked, before the hook's `unlock`, and while
  unlocked; the kept-frame rule drops their entries, and solvency is checked at the kept locked
  entries after them.
-/

namespace Blanc.V4.Exec

open Jaune Blanc.V4 Blanc.Chain Blanc.CL

def swallowCodeHex : String := "365f5f375f5f365f3473000000000004444c5dc75cb358380d2e3de08a905af15000"
def swallowCode : ByteArray := codeOf swallowCodeHex
def swallower : Address := 0x000000000000000000000000000000000000dead

def withSwallower (w : World) : World :=
  ⟨w.state.insert swallower ⟨1, 0, storageOf [], swallowCode⟩, w.transientStorage, w.storageWrites⟩

-- The errors seen here, named.
def selWrapped : Nat := selector "WrappedError(address,bytes4,bytes,bytes)"
def selInvalidResponse : Nat := selector "InvalidHookResponse()"
def selUnauthorizedFee : Nat := selector "UnauthorizedDynamicLPFeeUpdate()"
def selFeeTooLarge : Nat := selector "LPFeeTooLarge(uint24)"
def selAlreadyUnlocked : Nat := selector "AlreadyUnlocked()"

def callUpdateFee (k : PoolKey) (fee : Nat) : Bytes :=
  sel4 ("updateDynamicLPFee(" ++ keySig ++ ",uint24)") ++ k.idPre ++ w32 fee

/-- A callback that makes a failing call (an overdraft on the token), so the hook reverts. -/
def failing (sel : Nat) : Nat × Nat × HookCfg :=
  (sel, 0, ⟨0, zeroResponse sel, [{ target := token, data := callTransfer sender (hookFunds * 10) }]⟩)

def rev (name : String) (ops : List Op) (cfgs : List (Nat × Nat × HookCfg)) (sel : Nat) : HSession :=
  { name, ops, steps := [], cfgs, expectRevert := true, expectSel := some sel }

/-! ### Each callback reverts -/

def hX : Address := hookAt 0x3ff0
def kX : PoolKey := ⟨0, token, 3000, tickIx 60, hX⟩

def caseHookReverts : HCase := ⟨"hook reverts in each callback", hX, [
  rev "beforeInitialize reverts" [mgr (callInitialize kX Q)] [failing selBeforeInit] selWrapped,
  rev "afterInitialize reverts" [mgr (callInitialize kX Q)] [failing selAfterInit] selWrapped,
  sess "initialize" [mgr (callInitialize kX Q)] [.pool kX router (.init Q)],
  rev "beforeAddLiquidity reverts" [mgr (callModify kX (-600) 600 (10 ^ 18) 0)] [failing selBeforeAdd] selWrapped,
  rev "afterAddLiquidity reverts" [mgr (callModify kX (-600) 600 (10 ^ 18) 0)] [failing selAfterAdd] selWrapped,
  sess "add" [mgr (callModify kX (-600) 600 (10 ^ 18) 0)] [.pool kX router (.modify (-600) 600 (10 ^ 18) 0)],
  rev "beforeSwap reverts" [mgr (callSwap kX true (-(10 ^ 15)) (P (-300)))] [failing selBeforeSwap] selWrapped,
  rev "afterSwap reverts" [mgr (callSwap kX true (-(10 ^ 15)) (P (-300)))] [failing selAfterSwap] selWrapped,
  rev "beforeDonate reverts" [mgr (callDonate kX 10 10)] [failing selBeforeDonate] selWrapped,
  rev "afterDonate reverts" [mgr (callDonate kX 10 10)] [failing selAfterDonate] selWrapped,
  rev "beforeRemoveLiquidity reverts" [mgr (callModify kX (-600) 600 (-(10 ^ 18)) 0)] [failing selBeforeRemove] selWrapped,
  rev "afterRemoveLiquidity reverts" [mgr (callModify kX (-600) 600 (-(10 ^ 18)) 0)] [failing selAfterRemove] selWrapped,
  sess "remove" [mgr (callModify kX (-600) 600 (-(10 ^ 18)) 0)] [.pool kX router (.modify (-600) 600 (-(10 ^ 18)) 0)]], false⟩

/-! ### Malformed responses, and deltas without their flags -/

def resp (sel : Nat) (b : Bytes) : Nat × Nat × HookCfg := (sel, 0, ⟨0, b, []⟩)

def caseBadResponses : HCase := ⟨"malformed responses; deltas without flags", hX, [
  sess "initialize" [mgr (callInitialize kX Q)] [.pool kX router (.init Q)],
  rev "beforeAddLiquidity returns another selector" [mgr (callModify kX (-600) 600 (10 ^ 18) 0)]
    [resp selBeforeAdd (selWord selAfterAdd)] selInvalidResponse,
  rev "beforeAddLiquidity returns 31 bytes" [mgr (callModify kX (-600) 600 (10 ^ 18) 0)]
    [resp selBeforeAdd ((selWord selBeforeAdd).take 31)] selInvalidResponse,
  { sess "add; afterAdd returns (-5, -7) without the delta flag: ignored"
      [mgr (callModify kX (-600) 600 (10 ^ 18) 0)] [.pool kX router (.modify (-600) 600 (10 ^ 18) 0)] with
    cfgs := [resp selAfterAdd (afterAddRet (-5) (-7))], hookPosted := some (0, 0) },
  rev "beforeSwap returns 64 bytes" [mgr (callSwap kX true (-(10 ^ 15)) (P (-300)))]
    [resp selBeforeSwap (selWord selBeforeSwap ++ w32 0)] selInvalidResponse,
  rev "beforeDonate returns nothing" [mgr (callDonate kX 10 10)] [resp selBeforeDonate []] selInvalidResponse,
  { sess "swap; beforeSwap delta (10^12, 3) and afterSwap 11 without the flags: ignored, afterSwap 32 bytes accepted"
      [mgr (callSwap kX true (-(10 ^ 15)) (P (-300)))] [.pool kX router (.swap true (-(10 ^ 15)) (P (-300)) 0)] with
    cfgs := [resp selBeforeSwap (beforeSwapRet (10 ^ 12) 3 0), resp selAfterSwap (selWord selAfterSwap)],
    hookPosted := some (0, 0) },
  { sess "remove; afterRemove (3, 4) without the flag: ignored"
      [mgr (callModify kX (-600) 600 (-(10 ^ 18)) 0)] [.pool kX router (.modify (-600) 600 (-(10 ^ 18)) 0)] with
    cfgs := [resp selAfterRemove (afterRemoveRet 3 4)], hookPosted := some (0, 0) }], false⟩

def caseBadDeltaResponse : HCase := ⟨"a 32-byte afterSwap response with the delta flag", hD, [
  sess "initialize" [mgr (callInitialize kD Q)] [.pool kD router (.init Q)],
  sess "add" [mgr (callModify kD (-600) 600 (10 ^ 18) 0)] [.pool kD router (.modify (-600) 600 (10 ^ 18) 0)],
  rev "afterSwap returns 32 bytes" [mgr (callSwap kD true (-(10 ^ 15)) (P (-300)))]
    [resp selAfterSwap (selWord selAfterSwap)] selInvalidResponse,
  rev "afterAddLiquidity returns 96 bytes" [mgr (callModify kD (-600) 600 (10 ^ 17) 1)]
    [resp selAfterAdd (afterAddRet 0 0 ++ w32 0)] selInvalidResponse], false⟩

/-! ### Re-entry from the initialisation callbacks -/

def hI : Address := hookAt (fBeforeInit + fAfterInit + fAfterAdd)
def kI : PoolKey := ⟨0, token, 3000, tickIx 60, hI⟩

def caseInitReentry : HCase := ⟨"re-entry from beforeInitialize and afterInitialize", hI, [
  { sess "initialize; beforeInitialize initialises another pool, afterInitialize adds liquidity to this one"
      [mgr (callInitialize kI Q)]
      [.pool kB hI (.init Q), .pool kI router (.init Q), .pool kI hI (.modify (-60) 60 (10 ^ 17) 0)] with
    cfgs := [(selBeforeInit, 0, ⟨0, zeroResponse selBeforeInit, [hm (callInitialize kB Q)]⟩),
             (selAfterInit, 0, ⟨0, zeroResponse selAfterInit, [hm (callModify kI (-60) 60 (10 ^ 17) 0)]⟩)],
    counts := [(selBeforeInit, 1), (selAfterInit, 1), (selAfterAdd, 0)] },
  { sess "the router adds to the new pool" [mgr (callModify kI (-600) 600 (10 ^ 18) 0)]
      [.pool kI router (.modify (-600) 600 (10 ^ 18) 0)] with counts := [(selAfterAdd, 1)] },
  { sess "the hook removes its position" [hm (callModify kI (-60) 60 (-(10 ^ 17)) 0)]
      [.pool kI hI (.modify (-60) 60 (-(10 ^ 17)) 0)] with hookCaller := true }], false⟩

/-! ### The dynamic fee, `unlock` while unlocked -/

def hY : Address := hookAt fBeforeSwap
def kY : PoolKey := ⟨0, token, 0x800000, tickIx 60, hY⟩

def caseDynamicUpdate : HCase := ⟨"updateDynamicLPFee", hY, [
  sess "initialize" [mgr (callInitialize kY Q)] [.pool kY router (.init Q)],
  sess "add" [mgr (callModify kY (-600) 600 (10 ^ 18) 0)] [.pool kY router (.modify (-600) 600 (10 ^ 18) 0)],
  sess "the hook sets the LP fee to 3000" [{ target := hY, data := script [hm (callUpdateFee kY 3000)] false }]
    [.pool kY hY (.lpFee 3000)],
  rev "the router sets it" [mgr (callUpdateFee kY 500)] [] selUnauthorizedFee,
  { sess "the hook sets 1000001 (above the cap)" [{ target := hY, data := script [hm (callUpdateFee kY 1000001)] false }]
      [.pool kY hY (.lpFee 1000001)] with expectSel := some selFeeTooLarge },
  sess "swap at the new fee" [mgr (callSwap kY true (-(10 ^ 15)) (P (-300)))]
    [.pool kY router (.swap true (-(10 ^ 15)) (P (-300)) 0)],
  rev "unlock while unlocked" [mgr (callUnlock [])] [] selAlreadyUnlocked], false⟩

/-! ### Reverted subframes inside successful sessions -/

def hS : Address := hookAt fAfterAdd
def kS : PoolKey := ⟨0, token, 3000, tickIx 60, hS⟩

def caseSubframes : HCase := ⟨"reverted subframes in successful sessions", hS, [
  sess "initialize, add" [mgr (callInitialize kS Q), mgr (callModify kS (-600) 600 (10 ^ 18) 0)]
    [.pool kS router (.init Q), .pool kS router (.modify (-600) 600 (10 ^ 18) 0)],
  { sess "locked: a swallowed modifyLiquidity (ManagerLocked), then the hook's unlock adds"
      [hm (callModify kS (-120) 120 (10 ^ 17) 0)] [.pool kS hS (.modify (-120) 120 (10 ^ 17) 0)] with
    hookCaller := true, pre := [{ target := swallower, data := callModify kS (-60) 60 1000 0 }] },
  sess "unlocked: a swallowed swap past its limit, then a swap"
    [{ target := swallower, data := callSwap kS true (-(10 ^ 15)) 1 }, mgr (callSwap kS true (-(10 ^ 15)) (P (-300)))]
    [.pool kS router (.swap true (-(10 ^ 15)) (P (-300)) 0)],
  sess "remove" [mgr (callModify kS (-600) 600 (-(10 ^ 18)) 0)] [.pool kS router (.modify (-600) 600 (-(10 ^ 18)) 0)]], false⟩

#eval show IO Unit from do
  for c in [caseHookReverts, caseBadResponses, caseBadDeltaResponse, caseInitReentry, caseDynamicUpdate] do
    runHCase c
  runHCase caseSubframes withSwallower

end Blanc.V4.Exec
