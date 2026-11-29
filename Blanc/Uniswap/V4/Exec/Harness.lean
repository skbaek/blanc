import Jaune.MessageCall.Exec
import Blanc.Uniswap.V4.Layout

/-!
# The execution harness: the deployed PoolManager run in Jaune (unit exec)

Runs the deployed runtime (`Blanc.V4.managerCode`, at its mainnet address, which the runtime
embeds) in Jaune's checked interpreter (`Jaune.Frame.runTop`, the total interpreter `exec` with
the top-level settlement) from a constructed state, through real calls:

* `routerCode` (the session's caller and the manager's callback target) and `tokenCode`
  (currency 1, a minimal ERC-20) are raw bytecode, assembled by `scripts/uniswap-exec/asm.py`
  (which `--check`s the two literals below against its own output). The router, called by
  anyone but the manager, forwards its calldata to the manager; called back with
  `unlockCallback(bytes)` it replays a list of calls (`Op`), collects every returndata, and
  returns them ABI-encoded as `bytes`, or, for a dry run, reverts with them.
* A **session** (`session`) is one top-level message from `sender` to the router carrying
  `unlock(script)`. It is first run dry (the same calls then a revert), the amounts each delta
  call returned are summed per currency, and the session is run again with the settlement calls
  appended: `settle` with value for ether, `sync`, `transfer`, `settle` for the token, `take`
  for a credit. A settled session ends with the manager locked and no nonzero delta.

Between top-level messages the transient storage is emptied (each message stands for one
transaction). Gas is the frame's: the message's grant minus the gas it keeps, with no intrinsic
charge and no transaction settlement. Nothing here is a model; every number is read from the
world Jaune's interpreter leaves.
-/

namespace Blanc.V4.Exec

open Jaune Blanc.V4 Blanc.Chain

/-! ### The raw contracts (`scripts/uniswap-exec/asm.py`) -/

def routerCodeHex : String := "3373000000000004444c5dc75cb358380d2e3de08a901461004a57365f5f375f5f365f5f73000000000004444c5dc75cb358380d2e3de08a905af13d5f5f3e610046573d5ffd5b3d5ff35b6044617f0052602435604401617f20526040617f40525b617f2051617f005110156100f157617f00513580156100e657617f00516040013580617f0051606001618000375f5f82618000617f005160200135865af1617f40513d81523d5f826020013e3d601f0160051c60051b01602001617f40526100cb573d5f5f3e3d5ffd5b601f0160051c60051b606001617f005101617f005250610061565b6040617f4051036040fd5b6040617f40510360205260205f52617f40515ff3"

def tokenCodeHex : String := "5f3560e01c806370a082311461001d5763a9059cbb14610028575f5ffd5b600435545f5260205ff35b335460243580821061004c5780820333556004355401600435555060015f5260205ff35b5f5ffd"

def codeOf (s : String) : ByteArray := ⟨⟨(Hex.toBytes s).getD []⟩⟩

def routerCode : ByteArray := codeOf routerCodeHex
def tokenCode : ByteArray := codeOf tokenCodeHex

/-! ### Accounts -/

/-- The externally owned account that sends every session. -/
def sender : Address := 0x00000000000000000000000000000000005e0de5
/-- The router. -/
def router : Address := 0x000000000000000000000000000000000000a11c
/-- The token, currency 1 of every pool here (currency 0 is native ether). -/
def token : Address := 0x0000000000000000000000000000000000007070
/-- The manager's owner, mainnet's (slot 0). -/
def owner : Address := 0x1a9c8182c09f50c8318d769245bea52c32be35bc

/-- What the router holds at the start: ether and tokens. -/
def routerFunds : Nat := 10 ^ 40

def storageOf (l : List (Nat × Nat)) : Storage :=
  l.foldl (fun (s : Storage) (kv : Nat × Nat) => Std.TreeMap.insert s kv.1.toU256 kv.2.toU256)
    (Std.TreeMap.empty : Std.TreeMap U256 U256 compare)

/-- The constructed state: the manager as its creation leaves it (owner at slot 0, no ether),
the router with ether, the token with the router's balance. -/
def initState : State :=
  (((Std.TreeMap.empty : State).insert manager
      ⟨1, 0, storageOf [(0, owner.toU256.toNat)], managerCode⟩).insert router
      ⟨1, routerFunds.toU256, storageOf [], routerCode⟩).insert token
      ⟨1, 0, storageOf [(router.toU256.toNat, routerFunds)], tokenCode⟩

def initWorld : World := ⟨initState, .empty, .emptyWithCapacity⟩

/-! ### Running a message -/

/-- The block every message runs in: BPO2's rules (the mainnet fork in force), mainnet's chain
id, a 60M gas limit. -/
def block : BlockContext :=
  { (default : BlockContext) with
    fork := .bpo2, chainId := 1, gasLimit := 60000000, number := 24000000,
    timestamp := (1770000000 : Nat).toU256 }

def msgGas : Nat := 2000000000

/-- What a top-level message leaves. -/
inductive RunOutcome where
  | success (output : Bytes) (gasUsed : Nat) (world : World) (logs : List Log)
  | revert (output : Bytes) (gasUsed : Nat)
  | halt (reason : String)
  | fault (reason : String)

/-- Run one top-level call message on `w`. -/
def runCall (w : World) (caller dst : Address) (value : Nat) (data : Bytes) : RunOutcome :=
  let message : Message := {
    context := {
      caller := caller, recipient := dst, value := value.toU256, calldata := data
      code := w.state.getCode dst, depthLeft := 1024, isStatic := false, block := block
      tx := { origin := caller, gasPrice := 0, blobVersionedHashes := [], originalState := w.state } }
    kind := .call, target := some dst, codeAddress := some dst, gas := msgGas
    transfersValue := true, disablePrecompiles := false, stateGasGrant := 0 }
  let accessed : AddressSet := (Std.HashSet.emptyWithCapacity.insert caller).insert dst
  let f : Frame := ⟨message, message.initialCheckpoint w accessed .emptyWithCapacity
    .emptyWithCapacity .emptyWithCapacity⟩
  match f.runTop.map Frame.TopResult.result with
  | .error e => .fault (repr e.toEvmError |>.pretty)
  | .ok (.success out gasLeft _ world sub _) => .success out (msgGas - gasLeft) world sub.logs
  | .ok (.revert out gasLeft _ _) => .revert out (msgGas - gasLeft)
  | .ok (.halt reason _ _) => .halt (repr reason |>.pretty)

/-- The world a new transaction starts from: no transient storage, no write set. -/
def nextTx (w : World) : World := ⟨w.state, .empty, .emptyWithCapacity⟩

/-! ### ABI encoding -/

def w32 (x : Nat) : Bytes := wordOf x
def i32 (x : Int) : Bytes := intWord x
def a32 (a : Address) : Bytes := addrWord a
def sel4 (sig : String) : Bytes := (wordOf (selector sig)).drop 28
def pad32 (b : Bytes) : Bytes := b ++ List.replicate ((32 - b.length % 32) % 32) 0

def callInitialize (k : PoolKey) (sqrtP : Nat) : Bytes :=
  sel4 ("initialize(" ++ keySig ++ ",uint160)") ++ k.idPre ++ w32 sqrtP

def callModify (k : PoolKey) (lo hi d : Int) (salt : Nat) : Bytes :=
  sel4 ("modifyLiquidity(" ++ keySig ++ ",(int24,int24,int256,bytes32),bytes)") ++ k.idPre ++
    i32 lo ++ i32 hi ++ i32 d ++ w32 salt ++ w32 0x140 ++ w32 0

def callSwap (k : PoolKey) (zeroForOne : Bool) (amountSpecified : Int) (limit : Nat) : Bytes :=
  sel4 ("swap(" ++ keySig ++ ",(bool,int256,uint160),bytes)") ++ k.idPre ++
    w32 (if zeroForOne then 1 else 0) ++ i32 amountSpecified ++ w32 limit ++ w32 0x120 ++ w32 0

def callDonate (k : PoolKey) (a0 a1 : Nat) : Bytes :=
  sel4 ("donate(" ++ keySig ++ ",uint256,uint256,bytes)") ++ k.idPre ++ w32 a0 ++ w32 a1 ++
    w32 0x100 ++ w32 0

def callSettle : Bytes := sel4 "settle()"
def callSync (c : Address) : Bytes := sel4 "sync(address)" ++ a32 c
def callTake (c dst : Address) (amount : Nat) : Bytes :=
  sel4 "take(address,address,uint256)" ++ a32 c ++ a32 dst ++ w32 amount
def callTransfer (dst : Address) (amount : Nat) : Bytes :=
  sel4 "transfer(address,uint256)" ++ a32 dst ++ w32 amount
def callBalanceOf (a : Address) : Bytes := sel4 "balanceOf(address)" ++ a32 a
def callSetController (a : Address) : Bytes := sel4 "setProtocolFeeController(address)" ++ a32 a
def callSetProtocolFee (k : PoolKey) (fee : Nat) : Bytes :=
  sel4 ("setProtocolFee(" ++ keySig ++ ",uint24)") ++ k.idPre ++ w32 fee
def callUnlock (data : Bytes) : Bytes :=
  sel4 "unlock(bytes)" ++ w32 0x20 ++ w32 data.length ++ pad32 data

/-! ### Scripts -/

/-- One call the router makes inside the callback. `delta` marks a call whose first returned word
is the caller's `BalanceDelta` (`modifyLiquidity`, `swap`, `donate`). -/
structure Op where
  target : Address
  value : Nat := 0
  data : Bytes
  delta : Bool := false

def Op.encode (o : Op) : Bytes := a32 o.target ++ w32 o.value ++ w32 o.data.length ++ pad32 o.data

def mgr (data : Bytes) (delta := false) : Op := { target := manager, data, delta }

/-- The script's bytes; `dry` appends the record (target 0) that reverts with the buffer. -/
def script (ops : List Op) (dry : Bool) : Bytes :=
  (ops.map Op.encode).flatten ++ (if dry then a32 0 ++ w32 0 ++ w32 0 else [])

def wordAt (b : Bytes) (off : Nat) : Nat := (Bytes.toU256 ((b.drop off ++ List.replicate 32 0).take 32)).toNat

/-- Split a well-formed router buffer (`len ‖ data padded` records, exactly filling it) into
returndatas; `none` for anything else (such as a failing call's revert data). -/
def splitBufferE : Nat → Bytes → Option (List Bytes)
  | 0, _ => none
  | fuel + 1, b =>
    if b.isEmpty then some [] else
    if b.length < 32 then none else
    let n := wordAt b 0
    let padded := (n + 31) / 32 * 32
    if b.length < 32 + padded then none else
    (splitBufferE fuel (b.drop (32 + padded))).map ((b.drop 32).take n :: ·)

/-- The returndatas of a router buffer, empty when it is not well formed. -/
def splitBuffer (fuel : Nat) (b : Bytes) : List Bytes := (splitBufferE fuel b).getD []

/-- The returndatas of a settled session's output (`abi.encode(bytes buffer)`, as `unlock`
returns it). -/
def returnsOfOutput (out : Bytes) : List Bytes :=
  let n := wordAt out 32
  splitBuffer 4096 ((out.drop 64).take n)

/-! ### Sessions -/

/-- The sum, per side, of the deltas the delta-carrying calls returned. -/
def netDelta (ops : List Op) (rets : List Bytes) (i : Fin 2) : Int :=
  ((ops.zip rets).filter (·.1.delta)).foldl (fun acc p => acc + balanceDeltaPart (wordAt p.2 0) i) 0

/-- The calls that settle a net delta of `n0` ether and `n1` token (from the caller's side:
negative is owed to the manager). -/
def settleOps (n0 n1 : Int) : List Op :=
  (if n1 < 0 then [mgr (callSync token), { target := token, data := callTransfer manager n1.natAbs },
      mgr callSettle]
   else if n1 > 0 then [mgr (callTake token router n1.natAbs)] else []) ++
  (if n0 < 0 then [{ target := manager, value := n0.natAbs, data := callSettle }]
   else if n0 > 0 then [mgr (callTake 0 router n0.natAbs)] else [])

/-- A settled session's record. -/
structure Session where
  /-- The calls made, the settlement appended. -/
  ops : List Op
  /-- Their returndatas. -/
  rets : List Bytes
  gasUsed : Nat
  /-- The world the message leaves, transient storage included. -/
  post : World
  logs : List Log

/-- Run a session of `ops` on `w`: dry, then settled. `none`-like failures are reported in the
`Except` channel with the revert data. -/
def session (w : World) (ops : List Op) : Except String Session := do
  let dry := runCall w sender router 0 (callUnlock (script ops true))
  let rets ← match dry with
    | .revert out _ =>
      let rets := splitBuffer 4096 out
      if rets.length = ops.length then pure rets
      else throw s!"dry run reverted with {rets.length} of {ops.length} returns: {Bytes.toHex out}"
    | .success out _ _ _ => throw s!"dry run did not revert: {Bytes.toHex out}"
    | .halt r => throw s!"dry run halted: {r}"
    | .fault r => throw s!"dry run faulted: {r}"
  let all := ops ++ settleOps (netDelta ops rets 0) (netDelta ops rets 1)
  match runCall w sender router 0 (callUnlock (script all false)) with
  | .success out gas post logs =>
    let rets := returnsOfOutput out
    if rets.length = all.length then pure ⟨all, rets, gas, post, logs⟩
    else throw s!"settled run returned {rets.length} of {all.length} returns"
  | .revert out _ => throw s!"settled run reverted: {Bytes.toHex out}"
  | .halt r => throw s!"settled run halted: {r}"
  | .fault r => throw s!"settled run faulted: {r}"

/-! ### Reading the world -/

def etherOf (w : World) (a : Address) : Nat := (w.state.get a).balance.toNat
def tokenOf (w : World) (a : Address) : Nat :=
  ((w.state.get token).storage.get a.toU256.toNat.toU256).toNat

/-- The manager's storage words that differ between two worlds: `(slot, before, after)`. -/
def managerWrites (before after : World) : List (Nat × Nat × Nat) :=
  let sb := (before.state.get manager).storage
  let sa := (after.state.get manager).storage
  let keys := (sb.toList.map (·.1) ++ sa.toList.map (·.1)).eraseDups
  (keys.filterMap fun k =>
    let b := (sb.get k).toNat
    let a := (sa.get k).toNat
    if a = b then none else some (k.toNat, b, a))

/-- The slots the layout (`Blanc.V4`'s readers) names for a pool, some ticks, some bitmap word
positions and some positions, with the manager's fixed slots and both currencies' protocol-fee
buckets. -/
def namedSlots (k : PoolKey) (ts : List Int) (wps : List Int) (ps : List Pos) : List (String × Nat) :=
  [("owner", 0), ("protocolFeeController", 2),
   ("protocolFeesAccrued[ether]", hashSlot (feesPre 0) 0),
   ("protocolFeesAccrued[token]", hashSlot (feesPre token) 0),
   ("slot0", poolBase k), ("feeGrowthGlobal0", (poolBase k + 1) % 2 ^ 256),
   ("feeGrowthGlobal1", (poolBase k + 2) % 2 ^ 256), ("liquidity", (poolBase k + 3) % 2 ^ 256)] ++
  (ts.map fun t => [(s!"ticks[{t}].liquidity", hashSlot (tickPre k t) 0),
    (s!"ticks[{t}].outside0", hashSlot (tickPre k t) 1),
    (s!"ticks[{t}].outside1", hashSlot (tickPre k t) 2)]).flatten ++
  (wps.map fun p => (s!"tickBitmap[{p}]", hashSlot (bitmapPre k p) 0)) ++
  (ps.map fun p => [(s!"position[{p.lo.val},{p.hi.val},{p.salt.toNat}].liquidity", hashSlot (positionPre p) 0),
    (s!"position[{p.lo.val},{p.hi.val},{p.salt.toNat}].last0", hashSlot (positionPre p) 1),
    (s!"position[{p.lo.val},{p.hi.val},{p.salt.toNat}].last1", hashSlot (positionPre p) 2)]).flatten

/-- Each write named by the layout, or `?` for a slot it does not name. -/
def nameWrites (names : List (String × Nat)) (ws : List (Nat × Nat × Nat)) :
    List (String × Nat × Nat × Nat) :=
  ws.map fun (s, b, a) => ((names.find? (·.2 = s)).map (·.1) |>.getD "?", s, b, a)

/-- A comparison row: what is compared, the bytecode's value, the definition's, and agreement. -/
structure Row where
  name : String
  observed : String
  expected : String
deriving Repr

def Row.ok (r : Row) : Bool := r.observed == r.expected

def row {α : Type} [ToString α] (name : String) (observed expected : α) : Row :=
  ⟨name, toString observed, toString expected⟩

def Row.render (r : Row) : String :=
  (if r.ok then "OK   " else "DIFF ") ++ r.name ++ ": bytecode " ++ r.observed ++
    (if r.ok then "" else " / definition " ++ r.expected)

/-- Print the rows; fail (and so fail the module) if any differs, unless `allowDiff`. -/
def report (title : String) (rows : List Row) (allowDiff := false) : IO Unit := do
  IO.println s!"== {title}: {rows.length} comparisons, {(rows.filter (!·.ok)).length} differ"
  for r in rows do IO.println r.render
  if !allowDiff && rows.any (!·.ok) then throw (IO.userError s!"{title}: a comparison differs")

end Blanc.V4.Exec
