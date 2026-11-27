import Blanc.Uniswap.V4.Exec.Harness

/-!
# A scriptable hook in raw bytecode (unit exec, second run)

`hookCode` (`scripts/uniswap-exec/asm.py`, `HOOK`) is placed at addresses whose low fourteen
bits carry the permission flags a case needs (`hookAt`). Called by the manager, it picks the
config for the callback's selector and invocation count (`HookCfg`: a list of calls to replay,
into the manager or elsewhere, and the bytes to return, or the collected returndata as
`bytes`, or a revert with them); when no config was given for that invocation it uses the
selector's default, the response with no delta. Called by anyone else, it replays the calldata
as a list of calls (remote mode: the hook settling its own deltas, or the hook as a caller of
`unlock`). The configs live in the hook's storage and are written into the world before each
action (`withHook`), which also clears the invocation counters.
-/

namespace Blanc.V4.Exec

open Jaune Blanc.V4 Blanc.Chain

def hookCodeHex : String := "3373000000000004444c5dc75cb358380d2e3de08a901461003e57365f62010000376201000061ff005236620100000161ff2052600361ff60526100ce565b5f3560e01c805480600101825560201b8160401b1780541561005f5761006f565b508060401b67ffffffff00000000175b61ff80525060015b8061ff8051541061009b578061ff805101548160051b6200ffe00152600101610077565b50620100005161ff60526201002051601f0160051c60051b620100400161ff005261ff80515460051b620100000161ff20525b604061ff40525b61ff205161ff0051101561014c5761ff00515161ff0051604001515f5f8261ff005160600161ff005160200151865af161ff40513d81523d5f826020013e3d601f0160051c60051b0160200161ff4052610131573d5f5f3e3d5ffd5b601f0160051c60051b60600161ff00510161ff0052506100d5565b61ff60518015610170578060011461017c5760021461019257604061ff4051036040f35b50620100205162010040f35b50604061ff40510360205260205f5261ff40515ff35b604061ff4051036040fd"

def hookCode : ByteArray := codeOf hookCodeHex

/-! ### Permission flags (`Hooks.sol`, v4-core `v4.0.0`) -/

def fBeforeInit : Nat := 2 ^ 13
def fAfterInit : Nat := 2 ^ 12
def fBeforeAdd : Nat := 2 ^ 11
def fAfterAdd : Nat := 2 ^ 10
def fBeforeRemove : Nat := 2 ^ 9
def fAfterRemove : Nat := 2 ^ 8
def fBeforeSwap : Nat := 2 ^ 7
def fAfterSwap : Nat := 2 ^ 6
def fBeforeDonate : Nat := 2 ^ 5
def fAfterDonate : Nat := 2 ^ 4
def fBeforeSwapDelta : Nat := 2 ^ 3
def fAfterSwapDelta : Nat := 2 ^ 2
def fAfterAddDelta : Nat := 2 ^ 1
def fAfterRemoveDelta : Nat := 2 ^ 0

/-- The hook's address for a set of flags: `0xb00c0000` plus the flags in the low 14 bits. -/
def hookAt (flags : Nat) : Address := Nat.toAddress (0xb00c0000 + flags)

/-! ### Selectors -/

def paramsSig : String := "(int24,int24,int256,bytes32)"
def selBeforeInit : Nat := selector ("beforeInitialize(address," ++ keySig ++ ",uint160)")
def selAfterInit : Nat := selector ("afterInitialize(address," ++ keySig ++ ",uint160,int24)")
def selBeforeAdd : Nat := selector ("beforeAddLiquidity(address," ++ keySig ++ "," ++ paramsSig ++ ",bytes)")
def selBeforeRemove : Nat :=
  selector ("beforeRemoveLiquidity(address," ++ keySig ++ "," ++ paramsSig ++ ",bytes)")
def selAfterDonate : Nat := selector ("afterDonate(address," ++ keySig ++ ",uint256,uint256,bytes)")
def selUnlockCallback : Nat := selector "unlockCallback(bytes)"

/-- A selector as a left-aligned word. -/
def selWord (s : Nat) : Bytes := wordOf (s * 2 ^ 224)

/-- The response with no delta, of the length the manager requires: 96 bytes for
`beforeSwap` (selector, `BeforeSwapDelta`, fee), 64 for the three `after` hooks that can return
a delta, 32 otherwise. -/
def zeroResponse (s : Nat) : Bytes :=
  if s = selBeforeSwap then selWord s ++ w32 0 ++ w32 0
  else if s = selAfterSwap ∨ s = selAfterAdd ∨ s = selAfterRemove then selWord s ++ w32 0
  else selWord s

def hookSels : List Nat :=
  [selBeforeInit, selAfterInit, selBeforeAdd, selAfterAdd, selBeforeRemove, selAfterRemove,
   selBeforeSwap, selAfterSwap, selBeforeDonate, selAfterDonate]

/-! ### Configs -/

/-- What one invocation does: replay `calls`, then return `ret` (mode 0), return the collected
returndata as `bytes` (mode 1, for `unlockCallback`), or revert with it (mode 2). -/
structure HookCfg where
  mode : Nat := 0
  ret : Bytes := []
  calls : List Op := []

def HookCfg.blob (c : HookCfg) : Bytes :=
  w32 c.mode ++ w32 c.ret.length ++ pad32 c.ret ++ (c.calls.map Op.encode).flatten

def cfgKey (sel cnt : Nat) : Nat := sel * 2 ^ 64 + cnt * 2 ^ 32
def defaultCnt : Nat := 2 ^ 32 - 1

/-- The storage entries of one config. -/
def cfgEntries (sel cnt : Nat) (c : HookCfg) : List (Nat × Nat) :=
  let b := c.blob
  let n := b.length / 32
  (cfgKey sel cnt, n) :: (List.range n).map fun i => (cfgKey sel cnt + i + 1, wordAt b (32 * i))

/-- The hook's ether and token funds at the start. -/
def hookFunds : Nat := 10 ^ 40

/-- Place the hook at `a` with these configs (selector, invocation, config) over the defaults;
its balance is kept if it exists, and its counters start at zero. -/
def withHook (w : World) (a : Address) (cfgs : List (Nat × Nat × HookCfg)) : World :=
  let bal := if w.state.contains a then (w.state.get a).balance else hookFunds.toU256
  let entries := (hookSels.map fun s => cfgEntries s defaultCnt { ret := zeroResponse s }).flatten ++
    (cfgs.map fun (s, n, c) => cfgEntries s n c).flatten
  ⟨w.state.insert a ⟨1, bal, storageOf entries, hookCode⟩, w.transientStorage, w.storageWrites⟩

/-- Give an account tokens (the token's balance slot). -/
def withTokens (w : World) (a : Address) (amount : Nat) : World :=
  let t := w.state.get token
  ⟨w.state.insert token { t with storage := Std.TreeMap.insert t.storage a.toU256.toNat.toU256 amount.toU256 },
    w.transientStorage, w.storageWrites⟩

/-- The hook's invocation count of a selector. -/
def hookCount (w : World) (a : Address) (s : Nat) : Nat := ((w.state.get a).storage.get s.toU256).toNat

/-! ### The hook alone -/

def hookT : Address := hookAt (fBeforeSwap + fAfterSwap)

#eval show IO Unit from do
  let base := withTokens initWorld hookT hookFunds
  let cdSwap := sel4 ("beforeSwap(address," ++ keySig ++ ",(bool,int256,uint160),bytes)") ++ List.replicate 300 7
  let custom : Bytes := selWord selBeforeSwap ++ w32 5 ++ w32 (0x400000 + 3000)
  let w := withHook base hookT [(selBeforeSwap, 0, HookCfg.mk 0 custom [{ target := token, data := callTransfer sender 9 }])]
  let mut rows : List Row := []
  -- invocation 0: the config; invocation 1: the default
  match runCall w manager hookT 0 cdSwap with
  | .success out _ w1 _ =>
    rows := rows ++ [row "first beforeSwap returns the configured bytes" (Bytes.toHex out) (Bytes.toHex custom),
      row "its call ran (token moved)" (tokenOf w1 sender) 9, row "count 1" (hookCount w1 hookT selBeforeSwap) 1]
    match runCall (nextTx w1) manager hookT 0 cdSwap with
    | .success out _ w2 _ =>
      rows := rows ++ [row "second beforeSwap returns the default (96 bytes)" (Bytes.toHex out)
          (Bytes.toHex (zeroResponse selBeforeSwap)), row "count 2" (hookCount w2 hookT selBeforeSwap) 2]
    | _ => throw (IO.userError "second call failed")
  | _ => throw (IO.userError "first call failed")
  -- every selector's default
  for s in hookSels do
    match runCall (withHook base hookT []) manager hookT 0 ((selWord s).take 4 ++ List.replicate 64 0) with
    | .success out _ _ _ => rows := rows ++ [row s!"default response for {s}" (Bytes.toHex out) (Bytes.toHex (zeroResponse s))]
    | _ => rows := rows ++ [row s!"default response for {s}" "failed" "returns"]
  -- an ether transfer from the manager (empty calldata) returns nothing
  match runCall w manager hookT 0 [] with
  | .success out _ _ _ => rows := rows ++ [row "empty call returns nothing" out.length 0]
  | _ => rows := rows ++ [row "empty call" "failed" "returns"]
  -- remote mode: a script of token calls, raw buffer returned
  let ops : List Op := [{ target := token, data := callBalanceOf hookT }, { target := token, data := callTransfer sender 4 }]
  match runCall w sender hookT 0 (script ops false) with
  | .success out _ w3 _ =>
    rows := rows ++ [row "remote mode returns the raw buffer" ((splitBuffer 10 out).map (wordAt · 0)) [hookFunds, 1],
      row "remote mode moved tokens" (tokenOf w3 sender) 4]
  | _ => throw (IO.userError "remote call failed")
  -- mode 1 and mode 2 on unlockCallback
  let cbData := sel4 "unlockCallback(bytes)" ++ w32 0x20 ++ w32 0
  let w4 := withHook base hookT [(selUnlockCallback, 0, { mode := 1, calls := [{ target := token, data := callBalanceOf hookT }] }),
    (selUnlockCallback, 1, { mode := 2, calls := [{ target := token, data := callBalanceOf hookT }] })]
  match runCall w4 manager hookT 0 cbData with
  | .success out _ w5 _ =>
    rows := rows ++ [row "mode 1 returns abi(bytes buffer)" ((returnsOfOutput out).map (wordAt · 0)) [hookFunds]]
    match runCall (nextTx w5) manager hookT 0 cbData with
    | .revert out _ => rows := rows ++ [row "mode 2 reverts with the buffer" ((splitBuffer 10 out).map (wordAt · 0)) [hookFunds]]
    | _ => rows := rows ++ [row "mode 2 reverts" "no" "yes"]
  | _ => throw (IO.userError "mode 1 failed")
  -- a failing call inside a callback bubbles its revert
  let w6 := withHook base hookT [(selBeforeSwap, 0, HookCfg.mk 0 custom [{ target := token, data := callTransfer sender (hookFunds + 1) }])]
  match runCall w6 manager hookT 0 cdSwap with
  | .revert out _ => rows := rows ++ [row "a failing call bubbles (empty data)" out.length 0]
  | _ => rows := rows ++ [row "a failing call reverts" "no" "yes"]
  report "the hook alone" rows

end Blanc.V4.Exec
