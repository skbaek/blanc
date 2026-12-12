import Blanc.Uniswap.V4.Exec.Hook
import Blanc.Composition.Uniswap.V4.Exec.AdditionsCheck

/-!
# The additions statement's definitions, run on the deployed position manager (execute before proving)

Goal rule 4.1.14 for `v4_adds_as_asked_headline` (`Headline/IntegrityAdditions.lean`). Jaune runs
the deployed position manager (`Posm.code` at `Posm.addr`, `nextTokenId = 1`) against the deployed
manager (`Exec/Harness.lean`'s world), with the request bytes the statement defines
(`additionRequest`), and this module evaluates the statement's definitions on what ran:
`CarriesAddition`, `Addition.KeyFiledAsNamed`, `Payment.Settles` and `AddedAsAsked` with each of its
seven parts, through the computable checks of `Exec/AdditionsCheck.lean`, each proved to imply the
definition it checks. The call and what it did are `executionDid` of the run's top-level
execution, as the statement reads a block.

The runs, in one world, in order:

* pool A, no hook: a minting through `modifyLiquidities` (owner `1`, five bytes of hook data, the
  maxima exactly the specification's amounts, the payment two `SETTLE`s from the position
  manager's own funds); a swap; an increase (fees owed are reported); a swap the other way; an
  increase of figure zero, paid by `TAKE_PAIR` (the fee-collection path);
* pool B, a hook with `AFTER_REMOVE_LIQUIDITY` and its returns-delta bit, which takes 1000 wei on
  removal: a minting, then an increase of figure zero with `max0 = 1000` (the hook's share is
  charged, and `HookTakesNoShare` is false, so the exact part is not asked);
* pool C, a hook with `AFTER_ADD_LIQUIDITY` and its returns-delta bit, taking 1000 wei on
  addition: a minting with `max0` the specification's amount plus 1000, then an increase of figure
  zero (removal path, no share: the exact part holds, at zero);
* pool A again: a minting to the position manager itself (owner `2`) through
  `modifyLiquiditiesWithoutUnlock`, inside a session the router opened; the call is found among
  everything the transaction did (`everywhere`).

Controls, each run every build:

* **wrong maxima revert as the deployed code does**: the minting on A with `max0` or `max1` one
  below the specification's amount, and the zero-figure increase on B with `max0 = 999`, and the
  minting on C with `max0` one below its charge, each revert with the position manager's
  `MaximumAmountExceeded(maximum, amount)`, the amount being the specification's (plus the hook's
  share where it takes one);
* **a wrong figure or a wrong maximum makes the check fail**: on the minting run, `AddedAsAsked`
  with the figure one higher, or with a maximum one below what was charged, is refused by the
  check, at the parts that read them, and `CarriesAddition` with the other figure is refused;
* **the antecedent of the exact part bites**: on B's zero-figure increase and C's minting, where the
  hook takes a share, the exact equation itself is false.

The module fails to build if any of these differs. It is evidence that the definitions decode
what the deployed code does on these runs; it proves nothing about other runs. Not evaluated
here: the statement's history premises (`UnderManagerForks`, `ContractsInPlaceBy`,
`ManagerEmptyForPosmAt`, and `AdditionCertain`'s no call from the zero address after the position
manager's creation and `PositionSlotsApart`), since the contracts are placed in a constructed world
rather than created in a history. `AdditionCertain`'s filed-key part is `Addition.KeyFiledAsNamed`,
evaluated.
-/

namespace Blanc.V4.Witness.Additions

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline

/-! ### Running a top-level message as an execution -/

/-- The frame `runCall` (`Exec/Harness.lean`) runs: the same message, checkpoint and block. -/
def frameOf (w : World) (caller dst : Address) (value : Nat) (data : Bytes) : Frame :=
  let message : Message := {
    context := {
      caller := caller, recipient := dst, value := value.toU256, calldata := data
      code := w.state.getCode dst, depthLeft := 1024, isStatic := false, block := block
      tx := { origin := caller, gasPrice := 0, blobVersionedHashes := [], originalState := w.state } }
    kind := .call, target := some dst, codeAddress := some dst, gas := msgGas
    transfersValue := true, disablePrecompiles := false, stateGasGrant := 0 }
  let accessed : AddressSet := (Std.HashSet.emptyWithCapacity.insert caller).insert dst
  ⟨message, message.initialCheckpoint w accessed .emptyWithCapacity
    .emptyWithCapacity .emptyWithCapacity⟩

/-- A top-level call that succeeded, with what its code did and the world it leaves: the parts
of `executionDid`. -/
structure Ran where
  made : Call
  inside : List Item
  after : World

def describe : Except Fault Frame.Result → String
  | .ok (.success out ..) => s!"success {Bytes.toHex out}"
  | .ok (.revert out ..) => s!"revert {Bytes.toHex out}"
  | .ok (.halt ..) => "halt"
  | .error _ => "fault"

/-- Run a message as a top-level execution and read it as `executionDid` does. -/
def ran? (w : World) (caller dst : Address) (value : Nat) (data : Bytes) : Except String Ran := do
  let ex ← match (frameOf w caller dst value data).topLevelExecution? with
    | some ex => pure ex
    | none => throw "no code ran"
  match executionDid ex with
  | .call made inside after =>
    if succeeded made.result then pure ⟨made, inside, after⟩
    else throw s!"the call did not succeed: {describe made.result}"
  | .step _ => throw "not a call"

/-! ### The world -/

/-- The position manager's ether and token funds: it pays for the additions itself. -/
def posmFunds : Nat := 10 ^ 30

/-- The position manager as deployed (`nextTokenId = 1`), with funds. -/
def withPosm (w : World) : World :=
  withTokens ⟨w.state.insert Posm.addr ⟨1, posmFunds.toU256, storageOf [(Posm.nextTokenIdSlot, 1)],
    Posm.code⟩, w.transientStorage, w.storageWrites⟩ Posm.addr posmFunds

/-- The hook's share, in wei. -/
def share : Nat := 1000

/-- A `BalanceDelta` word: `amount0` in the high 128 bits. -/
def deltaWord (a0 a1 : Int) : Nat := Blanc.CL.wrapU 128 a0 * 2 ^ 128 + Blanc.CL.wrapU 128 a1

/-- Pool B's hook: `AFTER_REMOVE_LIQUIDITY` and `AFTER_REMOVE_LIQUIDITY_RETURNS_DELTA` (bits 8, 0). -/
def hookB : Address := hookAt (fAfterRemove + fAfterRemoveDelta)
/-- Pool C's hook: `AFTER_ADD_LIQUIDITY` and `AFTER_ADD_LIQUIDITY_RETURNS_DELTA` (bits 10, 1). -/
def hookC : Address := hookAt (fAfterAdd + fAfterAddDelta)

/-- A hook's first callback of selector `sel` takes the share in ether and returns it as its delta. -/
def takesShare (h : Address) (sel : Nat) : List (Nat × Nat × HookCfg) :=
  [(sel, 0, { ret := selWord sel ++ w32 (deltaWord share 0), calls := [mgr (callTake 0 h share)] })]

def keyA : PoolKey := ⟨0, token, 3000, tickIx 60, 0⟩
def keyB : PoolKey := ⟨0, token, 3000, tickIx 60, hookB⟩
def keyC : PoolKey := ⟨0, token, 3000, tickIx 60, hookC⟩
def sqrt0 : Nat := Blanc.CL.TickMath.sqrtPriceAtTick 300 + 777

def world0 : World :=
  withHook (withHook (withPosm initWorld) hookB (takesShare hookB selAfterRemove)) hookC
    (takesShare hookC selAfterAdd)

/-! ### Requests -/

def deadline : Nat := 1770000000 + 3600

def w128 (n : Nat) : Word128 := ⟨n % 2 ^ 128, Nat.mod_lt _ (by decide)⟩

def hd5 : Bytes := [1, 2, 3, 4, 5]

def askOf (L m0 m1 : Nat) (hd : Bytes) (h : hd.length < 2 ^ 32 := by decide) : AddAsk :=
  ⟨w128 L, w128 m0, w128 m1, hd, h⟩

/-- `SETTLE(currency, OPEN_DELTA, payerIsUser = false)`: the position manager pays its debt. -/
def settleOwn (c : Address) : PosmAction := ⟨0x0b, addrWord c ++ wordOf 0 ++ wordOf 0⟩

def paySettling : Payment := ⟨[], [settleOwn 0, settleOwn token]⟩
def payTaking : Payment := ⟨[], [⟨0x11, Lp.takePairParams 0 token sender⟩]⟩

def selMaxExceeded : Nat := selector "MaximumAmountExceeded(uint128,uint128)"

def maxExceeded (max amount : Nat) : Bytes := sel4 "MaximumAmountExceeded(uint128,uint128)" ++ w32 max ++ w32 amount

/-- The specification's amount on side `i` for figure `L` over `lo..hi`, at the pool's price in `w`. -/
def specUp (w : World) (key : PoolKey) (i : Fin 2) (L : Nat) (lo hi : Int) : Nat :=
  Blanc.CL.principalUp i L lo hi (sqrtPrice w key) (tick w key)

/-! ### Checks -/

def check (b : Bool) (what : String) : IO Unit := do
  IO.println s!"  [{if b then "ok" else "FAILS"}] {what}"
  unless b do throw (IO.userError s!"check fails: {what}")

def lastCallKind (liq : CallMade) : String :=
  match (callsAmong liq.inside).getLast? with
  | some last =>
    let s := calldataSelector last.call.message.context.calldata
    if s = selAfterAdd then "afterAddLiquidity" else if s = selAfterRemove then "afterRemoveLiquidity"
    else s!"selector {s}"
  | none => "none"

/-- Evaluate the statement's definitions on a call that carries an addition request. -/
def evaluate (entry : Entry) (move : Addition) (ask : AddAsk) (pay : Payment) (r : Ran) : IO Unit := do
  check (carriesB entry move ask pay r.made) "CarriesAddition"
  check (keyFiledB move r.made.start) "Addition.KeyFiledAsNamed where the call starts"
  check (paySettlesB pay) "Payment.Settles"
  let t := move.tokenId r.made.start
  let p := move.pos r.made.start
  match addedPartsB move ask r.made r.inside r.after with
  | none => throw (IO.userError "not exactly one liquidity call by the position manager, or it failed")
  | some (liq, out, parts) =>
    let poolRead := readsPoolIn liq.call liq.inside
    IO.println s!"  position {t.toNat}: liquidity {Lp.liquidity r.made.start t} -> {Lp.liquidity r.after t}, holder {(Lp.owner r.after t).toNat}, figure {ask.liquidity.val}"
    for side in [Side.token0, Side.token1] do
      IO.println s!"  side {repr side}: net of fees {netOfFees out side}, fees reported {feesReported out side}, max {ask.maxOn side}, spec {Blanc.CL.principalUp side.idx ask.liquidity.val p.lo p.hi (sqrtPrice poolRead p.key) (tick poolRead p.key)}, fees owed where the pool is read {Lp.feesOwed poolRead t side.idx}, snapshot {positionLast r.after p side.idx}"
    IO.println s!"  HookTakesNoShare: {hookTakesNoShareB p.key ask.liquidity.val}; the manager's last own call in the liquidity call: {lastCallKind liq}"
    for (name, b) in parts do check b s!"AddedAsAsked part {name}"
    check (addedAsAskedB move ask r.made r.inside r.after) "AddedAsAsked (addedAsAsked_of_check)"

/-- The mismatch control: the check refuses the run with `ask'`; print the parts that fail. -/
def refuses (move : Addition) (ask' : AddAsk) (r : Ran) (what : String) : IO Unit := do
  let failing := match addedPartsB move ask' r.made r.inside r.after with
    | some (_, _, parts) => (parts.filter fun (x : String × Bool) => !x.2).map Prod.fst
    | none => ["no single liquidity call"]
  check (!addedAsAskedB move ask' r.made r.inside r.after) s!"control: AddedAsAsked refused with {what}; failing parts {failing}"

def expectRevert (w : World) (data : Bytes) (expected : Bytes) (what : String) : IO Unit :=
  match runCall w sender Posm.addr 0 data with
  | .revert out _ => check (out == expected) s!"control: {what} reverts with {Bytes.toHex out}"
  | .success .. => throw (IO.userError s!"control: {what} succeeded")
  | .halt r => throw (IO.userError s!"control: {what} halted: {r}")
  | .fault r => throw (IO.userError s!"control: {what} faulted: {r}")

def runAdd (w : World) (move : Addition) (ask : AddAsk) (pay : Payment) : IO Ran :=
  IO.ofExcept ((ran? w sender Posm.addr 0 (additionRequest (.unlocking deadline) move ask pay)).mapError IO.userError)

def sessionOn (w : World) (ops : List Exec.Op) : IO World := do
  let s ← IO.ofExcept (session w ops |>.mapError IO.userError)
  pure (nextTx s.post)

#guard selMaxExceeded = 0x31e30ad0

/-! ### The runs -/

#eval show IO Unit from do
  -- the three pools
  let w ← sessionOn world0 [mgr (callInitialize keyA sqrt0), mgr (callInitialize keyB sqrt0),
    mgr (callInitialize keyC sqrt0)]
  IO.println s!"pools initialised; nextTokenId {(nextPositionNumber w).toNat}"
  -- A1: minting on A
  let L : Nat := 10 ^ 18
  let a0 := specUp w keyA 0 L (-600) 1200
  let a1 := specUp w keyA 1 L (-600) 1200
  let mintA : Addition := .mint keyA (tickIx (-600)) (tickIx 1200) 1
  let askA := askOf L a0 a1 hd5
  IO.println s!"== A1: mint on A, figure {L}, maxima the specification's amounts ({a0}, {a1})"
  expectRevert w (additionRequest (.unlocking deadline) mintA (askOf L (a0 - 1) a1 hd5) paySettling)
    (maxExceeded (a0 - 1) a0) "the minting with max0 one below"
  expectRevert w (additionRequest (.unlocking deadline) mintA (askOf L a0 (a1 - 1) hd5) paySettling)
    (maxExceeded (a1 - 1) a1) "the minting with max1 one below"
  let r ← runAdd w mintA askA paySettling
  -- the execution and the harness's runner agree on the reply
  match runCall w sender Posm.addr 0 (additionRequest (.unlocking deadline) mintA askA paySettling),
      r.made.result with
  | .success out gas _ _, .ok (.success out' gl ..) =>
    check (out == out' && gas == msgGas - gl) "the harness's runner gives the same reply and gas"
  | _, _ => throw (IO.userError "the runners disagree")
  evaluate (.unlocking deadline) mintA askA paySettling r
  refuses mintA (askOf (L + 1) a0 a1 hd5) r "the figure one higher"
  refuses mintA (askOf L (a0 - 1) a1 hd5) r "max0 one below the charge"
  refuses mintA (askOf L a0 a1 []) r "other hook data"
  check (!carriesB (.unlocking deadline) mintA (askOf (L + 1) a0 a1 hd5) paySettling r.made)
    "control: CarriesAddition refused with the figure one higher"
  let w := nextTx r.after
  -- a swap pays fees in ether
  let w ← sessionOn w [mgr (callSwap keyA true (-(10 ^ 16)) (Blanc.CL.TickMath.sqrtPriceAtTick (-6000))) (delta := true)]
  -- A2: increase
  let inc1 : Addition := .increase 1
  let askI := askOf (5 * 10 ^ 17) (10 ^ 30) (10 ^ 30) []
  IO.println "== A2: increase of position 1 by 5e17 after a swap"
  let r ← runAdd w inc1 askI paySettling
  evaluate (.unlocking deadline) inc1 askI paySettling r
  let w := nextTx r.after
  -- a swap the other way pays fees in the token
  let w ← sessionOn w [mgr (callSwap keyA false (-(10 ^ 16)) (Blanc.CL.TickMath.sqrtPriceAtTick 6000)) (delta := true)]
  -- A3: zero-figure increase, paid by TAKE_PAIR
  let askZ := askOf 0 0 0 []
  IO.println "== A3: increase of position 1 with figure zero (fee collection), TAKE_PAIR"
  let r ← runAdd w inc1 askZ payTaking
  evaluate (.unlocking deadline) inc1 askZ payTaking r
  let w := nextTx r.after
  -- B1: minting on B (the add path calls no hook)
  let b0 := specUp w keyB 0 L (-600) 1200
  let b1 := specUp w keyB 1 L (-600) 1200
  let mintB : Addition := .mint keyB (tickIx (-600)) (tickIx 1200) 1
  IO.println "== B1: mint on B (hook takes a share on removal only)"
  let r ← runAdd w mintB (askOf L b0 b1 []) paySettling
  evaluate (.unlocking deadline) mintB (askOf L b0 b1 []) paySettling r
  let w := nextTx r.after
  -- B2: zero-figure increase; the hook takes its share
  let inc2 : Addition := .increase 2
  IO.println "== B2: increase of position 2 with figure zero; the hook's after-remove callback takes 1000 wei"
  expectRevert w (additionRequest (.unlocking deadline) inc2 (askOf 0 (share - 1) 0 []) paySettling)
    (maxExceeded (share - 1) share) "the zero-figure increase with max0 = 999"
  let askB := askOf 0 share 0 []
  let r ← runAdd w inc2 askB paySettling
  evaluate (.unlocking deadline) inc2 askB paySettling r
  match addedPartsB inc2 askB r.made r.inside r.after with
  | some (liq, out, _) =>
    check (!exactB askB (inc2.pos r.made.start) (readsPoolIn liq.call liq.inside) out .token0)
      "control: the exact equation is false on side 0 (the hook took a share; HookTakesNoShare is false)"
  | none => throw (IO.userError "B2: no liquidity call")
  let w := nextTx r.after
  -- C1: minting on C; the hook takes its share on addition
  let c0 := specUp w keyC 0 L (-600) 1200
  let c1 := specUp w keyC 1 L (-600) 1200
  let mintC : Addition := .mint keyC (tickIx (-600)) (tickIx 1200) 1
  IO.println "== C1: mint on C; the hook's after-add callback takes 1000 wei"
  expectRevert w (additionRequest (.unlocking deadline) mintC (askOf L (c0 + share - 1) c1 []) paySettling)
    (maxExceeded (c0 + share - 1) (c0 + share)) "the minting with max0 one below the charge"
  let askC := askOf L (c0 + share) c1 []
  let r ← runAdd w mintC askC paySettling
  evaluate (.unlocking deadline) mintC askC paySettling r
  match addedPartsB mintC askC r.made r.inside r.after with
  | some (liq, out, _) =>
    check (!exactB askC (mintC.pos r.made.start) (readsPoolIn liq.call liq.inside) out .token0)
      "control: the exact equation is false on side 0 (the hook took a share; HookTakesNoShare is false)"
  | none => throw (IO.userError "C1: no liquidity call")
  let w := nextTx r.after
  -- C2: zero-figure increase on C: removal path, no share
  let inc3 : Addition := .increase 3
  IO.println "== C2: increase of position 3 with figure zero (the hook has no removal callback)"
  let r ← runAdd w inc3 askZ paySettling
  evaluate (.unlocking deadline) inc3 askZ paySettling r
  let w := nextTx r.after
  -- A4: minting to the position manager itself, through modifyLiquiditiesWithoutUnlock
  let mintA2 : Addition := .mint keyA (tickIx (-1200)) (tickIx 600) 2
  let askA2 := askOf L (10 ^ 30) (10 ^ 30) hd5
  IO.println "== A4: mint on A to the position manager (owner 2), modifyLiquiditiesWithoutUnlock in the router's session"
  let data := callUnlock (script [{ target := Posm.addr, data := additionRequest .withoutUnlock mintA2 askA2 paySettling }] false)
  let top ← IO.ofExcept ((ran? w sender router 0 data).mapError IO.userError)
  let found := (everywhere [Item.call top.made top.inside top.after]).filterMap fun
    | .call made inside after =>
      if carriesB .withoutUnlock mintA2 askA2 paySettling made then some (Ran.mk made inside after) else none
    | .step _ => none
  check (found.length == 1) s!"one call in the transaction carries the request ({found.length})"
  match found with
  | [r] => evaluate .withoutUnlock mintA2 askA2 paySettling r
  | _ => pure ()
  IO.println "== the additions statement's definitions hold on every run, and every control bites"

end Blanc.V4.Witness.Additions
