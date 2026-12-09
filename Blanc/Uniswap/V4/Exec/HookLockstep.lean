import Jaune.MessageCall.Trace
import Blanc.Uniswap.V4.Exec.Lockstep
import Blanc.Uniswap.V4.Exec.Hook

/-!
# Hook sessions in lockstep with the model, and the solvency moments (unit exec, second run)

A **hook session** (`HSession`) is one settled session in which hooks run: the router's calls,
the hook's configs (what each callback replays and returns), and the model's steps in the order
the bytecode performs them (`MStep`: a pool operation of a given owner on a given pool, or a
ledger movement a hook or the router makes without a pool: `take`, `mint`, `burn`, `clear`,
`settleFor`). The model has no hooks; hooks only reorder and split.

The session is run dry first, ending with four `exttload` probes of what the manager has
**posted** to the router and to the hook in each currency; then settled: the router settles its
part, and the hook settles its own (remote mode, called by the router). When the hook is the
caller (`hookCaller`), the top-level message goes to the hook and its `unlockCallback` config
carries the calls (dry: mode 2; settled: mode 1 with the hook's settlement).

Rows after each session: what the manager posted to the router and to the hook sums, per
currency, to the model's charges plus the ledger movements; the hook's posted part, when the test
states it; the protocol fees accrued; the model's image of every pool against the readers; every
storage write named by the layout; the hook's invocation counts when stated; locked at the end.

**The solvency moments** (`runTraced`): the settled run goes through Jaune's tracer
(`Jaune.Trace.runFrame`), which reports every frame entry with the world it starts from. At every
entry of a kept frame (its result and every enclosing frame's a success) where the manager is
locked, and at the end, the inequality is checked: each currency's balance against every
position's claim, the protocol fees and every claim-token balance. At the unlocked entries into a
hook's `afterAddLiquidity` or `afterSwap` the same difference is recorded, as the expected
non-instance (the books are updated, the caller's delta not yet posted).
-/

namespace Blanc.V4.Exec

open Jaune Blanc.V4 Blanc.Chain Blanc.CL

/-! ### The traced run -/

/-- A frame entry the tracer reported. -/
structure Entry where
  frame : Nat
  depth : Nat
  recipient : Address
  sel : Nat
  world : World

structure TraceLog where
  entries : Array Entry := #[]
  ok : Array (Nat × Bool) := #[]

def mkFrame (w : World) (caller dst : Address) (value : Nat) (data : Bytes) : Frame :=
  let message : Message := {
    context := {
      caller := caller, recipient := dst, value := value.toU256, calldata := data
      code := w.state.getCode dst, depthLeft := 1024, isStatic := false, block := block
      tx := { origin := caller, gasPrice := 0, blobVersionedHashes := [], originalState := w.state } }
    kind := .call, target := some dst, codeAddress := some dst, gas := msgGas
    transfersValue := true, disablePrecompiles := false, stateGasGrant := 0 }
  let accessed : AddressSet := (Std.HashSet.emptyWithCapacity.insert caller).insert dst
  ⟨message, message.initialCheckpoint w accessed .emptyWithCapacity .emptyWithCapacity .emptyWithCapacity⟩

def traceSink : Trace.Sink (StateM TraceLog)
  | .entered ctx fr (.run r) =>
    let e : Entry := ⟨ctx.frame, ctx.depth, fr.message.context.recipient,
      calldataSelector fr.message.context.calldata, r.state.world⟩
    modify fun s => { s with entries := s.entries.push e }
  | .settled ctx _ res =>
    let good : Bool := match res with | .ok r => !r.failed | .error _ => false
    modify fun s => { s with ok := s.ok.push (ctx.frame, good) }
  | _ => pure ()

/-- Run a message through the tracer: its outcome (as `runCall`), and the entries of kept frames. -/
def runTraced (w : World) (caller dst : Address) (value : Nat) (data : Bytes) :
    RunOutcome × List Entry × Nat :=
  let f := mkFrame w caller dst value data
  let (res, log) := (Trace.runTop traceSink f "exec").run {}
  let out : RunOutcome := match res.value with
    | .error e => .fault (repr e.toEvmError |>.pretty)
    | .ok (.success out gasLeft _ world sub _) => .success out (msgGas - gasLeft) world sub.logs
    | .ok (.revert out gasLeft _ _) => .revert out (msgGas - gasLeft)
    | .ok (.halt reason _ _) => .halt (repr reason |>.pretty)
  -- kept: the frame succeeded and so did every enclosing one (the latest entry one level up)
  let okOf (n : Nat) : Bool := (log.ok.find? (·.1 = n)).map (·.2) |>.getD false
  let es := log.entries.toList
  let rec kept (fuel : Nat) (e : Entry) (before : List Entry) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      okOf e.frame && (if e.depth ≤ 1 then true else
        match (before.filter (·.depth + 1 = e.depth)).getLast? with
        | some p => kept fuel p (before.filter (·.frame < p.frame))
        | none => false)
  let keptEs := es.filter fun e => kept 64 e (es.filter (·.frame < e.frame))
  (out, keptEs, es.length)

/-! ### Steps of the model -/

inductive PoolOp where
  | init (sqrtP : Nat)
  | modify (lo hi d : Int) (salt : Nat)
  | swap (zeroForOne : Bool) (amount : Int) (limit override : Nat)
  | donate (a0 a1 : Nat)
  | protocolFee (packed : Nat)
  | lpFee (fee : Nat)

inductive MStep where
  | pool (k : PoolKey) (owner : Address) (op : PoolOp)
  | ledger (c : Address) (amount : Int)

/-- The models of the pools so far, the positions used in each, and the running sums. -/
structure MState where
  pools : List (PoolKey × MPool) := []
  keys : List (PoolKey × Model.V4Key) := []

def MState.get (s : MState) (k : PoolKey) : Option MPool := (s.pools.find? (·.1 = k)).map (·.2)
def MState.set (s : MState) (k : PoolKey) (m : MPool) : MState :=
  { s with pools := (k, m) :: s.pools.filter (·.1 ≠ k) }

/-- Apply the steps: the new state, and per currency (ether, token) the expected posted sum and
protocol fees; `none` when the model reverts. -/
def applySteps (s : MState) : List MStep → Except String (Option (MState × (Int × Int) × (Nat × Nat)))
  | [] => .ok (some (s, (0, 0), (0, 0)))
  | .ledger c a :: rest => do
    match ← applySteps s rest with
    | none => pure none
    | some (s', (e, t), p) => pure (some (s', if c = 0 then (e + a, t) else (e, t + a), p))
  | .pool k owner op :: rest => do
    let mk : Model.V4Key := match op with
      | .modify lo hi _ salt => ⟨owner.toNat, lo, hi, salt⟩
      | _ => ⟨0, 0, 0, 0⟩
    let r : Option (MPool × Model.Charge) ← match op, s.get k with
      | .init p, _ => pure ((Model.initPool k.fee k.tickSpacing p).map (·, noCharge))
      | .modify _ _ d _, some m => pure (Model.modifyLiquidity m mk d)
      | .swap zf a l o, some m => match Model.swap m ⟨a, zf, l, o⟩ with
        | .ok out => pure (some (out.pool, out.charge))
        | .revert => pure none
        | .outOfFuel => throw "model swap out of fuel"
      | .donate a0 a1, some m => pure (Model.donate m a0 a1)
      | .protocolFee p, some m => pure ((Model.setProtocolFee m p).map (·, noCharge))
      | .lpFee f, some m => pure ((Model.setLPFee m f).map (·, noCharge))
      | _, none => pure none
    match r with
    | none => pure none
    | some (m', ch) =>
      let s1 := s.set k m'
      let s1 := match op with
        | .modify .. => if s1.keys.contains (k, mk) then s1 else { s1 with keys := s1.keys ++ [(k, mk)] }
        | _ => s1
      match ← applySteps s1 rest with
      | none => pure none
      | some (s', (e, t), (pe, pt)) =>
        -- the pool's currencies are (ether, token) in every case here
        pure (some (s', (e - ch.amount0, t - ch.amount1), (pe + ch.protocol0, pt + ch.protocol1)))

/-! ### Sessions -/

structure HSession where
  name : String
  /-- Built from the world before the session (amounts the test reads from the specification). -/
  dyn : Option (World → HSession) := none
  ops : List Op
  cfgs : List (Nat × Nat × HookCfg) := []
  steps : List MStep
  /-- What the manager posts to the hook (ether, token), when the test states it. -/
  hookPosted : Option (Int × Int) := none
  /-- Invocation counts the hook must show at the end (selector, count). -/
  counts : List (Nat × Nat) := []
  hookCaller : Bool := false
  /-- Calls the hook makes, as the top-level caller, before its `unlock` (hook-caller sessions). -/
  pre : List Op := []
  expectRevert : Bool := false
  /-- The selector the revert data must start with. -/
  expectSel : Option Nat := none
  /-- Extra rows from the worlds before and after and the router-level calls' returndata. -/
  extra : World → World → List Bytes → List Row := fun _ _ _ => []

def callExttload (slot : Nat) : Bytes := sel4 "exttload(bytes32)" ++ w32 slot

def probes (hook : Address) : List Op :=
  [router, hook].flatMap fun who => [(0 : Address), token].map fun c =>
    mgr (callExttload (hashSlot (deltaPre who c) 0))

/-- The calls that settle `who`'s posted delta (ether `n0`, token `n1`; negative is owed). -/
def settleFor' (who : Address) (n0 n1 : Int) : List Op :=
  (if n1 < 0 then [mgr (callSync token), { target := token, data := callTransfer manager n1.natAbs },
      mgr callSettle]
   else if n1 > 0 then [mgr (callTake token who n1.natAbs)] else []) ++
  (if n0 < 0 then [{ target := manager, value := n0.natAbs, data := callSettle }]
   else if n0 > 0 then [mgr (callTake 0 who n0.natAbs)] else [])

/-- What a session did on the bytecode. -/
inductive HRan where
  | ok (posted : List Int) (post : World) (entries : List Entry) (gas : Nat) (rets : List Bytes)
      (total : Nat)
  | reverted (data : Bytes)
  | failed (msg : String)

def runHSession (w : World) (hook : Address) (s : HSession) : HRan :=
  let w0 := withHook w hook s.cfgs
  let pr := probes hook
  let parsePosted (rets : List Bytes) : List Int := (rets.drop (rets.length - 4)).map (wrapI 256 <| wordAt · 0)
  if !s.hookCaller then
    match runCall w0 sender router 0 (callUnlock (script (s.ops ++ pr) true)) with
    | .revert out _ =>
      let rets := splitBuffer 4096 out
      if rets.length ≠ s.ops.length + 4 then .reverted out else
      let posted := parsePosted rets
      let hookSettle := settleFor' hook posted[2]! posted[3]!
      let settle := settleFor' router posted[0]! posted[1]! ++
        (if hookSettle.isEmpty then [] else [{ target := hook, data := script hookSettle false }])
      match runTraced w0 sender router 0 (callUnlock (script (s.ops ++ settle) false)) with
      | (.success out gas post _, es, n) => .ok posted post es gas (returnsOfOutput out) n
      | (.revert out _, _, _) => .failed s!"settled run reverted {Bytes.toHex out}"
      | (.halt r, _, _) => .failed r
      | (.fault r, _, _) => .failed r
    | .success out _ _ _ => .failed s!"dry run did not revert {Bytes.toHex out}"
    | .halt r => .failed r
    | .fault r => .failed r
  else
    let entry : Bytes := script (s.pre ++ [mgr (callUnlock [])]) false
    let wd := withHook w hook (s.cfgs ++ [(selUnlockCallback, 0, ⟨2, [], s.ops ++ pr⟩)])
    match runCall wd sender hook 0 entry with
    | .revert out _ =>
      let rets := splitBuffer 4096 out
      if rets.length ≠ s.ops.length + 4 then .reverted out else
      let posted := parsePosted rets
      let ws := withHook w hook (s.cfgs ++ [(selUnlockCallback, 0,
        ⟨1, [], s.ops ++ settleFor' hook posted[2]! posted[3]!⟩)])
      match runTraced ws sender hook 0 entry with
      | (.success out gas post _, es, n) => .ok posted post es gas (returnsOfOutput out) n
      | (.revert out _, _, _) => .failed s!"settled run reverted {Bytes.toHex out}"
      | (.halt r, _, _) => .failed r
      | (.fault r, _, _) => .failed r
    | .success out _ _ _ => .failed s!"dry run did not revert {Bytes.toHex out}"
    | .halt r => .failed r
    | .fault r => .failed r

/-! ### Rows -/

def posOfKey (k : PoolKey) (mk : Model.V4Key) : Pos := ⟨k, Nat.toAddress mk.owner, TickIndex.ofInt mk.lower, TickIndex.ofInt mk.upper, mk.salt.toU256⟩

def imageRowsK (k : PoolKey) (w : World) (m : MPool) (keys : List Model.V4Key) : List Row :=
  let v := m.toView
  let ts := ticksOf keys
  [row s!"image {k.fee}: sqrtPrice" (sqrtPrice w k) v.sqrtPrice, row s!"image {k.fee}: tick" (tick w k) v.tick,
   row s!"image {k.fee}: protocolFee" (protocolFee w k) v.protocolFee,
   row s!"image {k.fee}: lpFee" (lpFee w k) v.lpFee,
   row s!"image {k.fee}: liquidity" (liquidity w k) v.liquidity,
   row s!"image {k.fee}: feeGrowthGlobal0" (feeGrowthGlobal w k 0) v.feeGrowthGlobal0,
   row s!"image {k.fee}: feeGrowthGlobal1" (feeGrowthGlobal w k 1) v.feeGrowthGlobal1] ++
  (ts.map fun t => row s!"image {k.fee}: ticks[{t}]" (reprStr (tickInfo w k t)) (reprStr (v.ticks t))) ++
  ((wordsOf k ts).map fun p => row s!"image {k.fee}: tickBitmap[{p}]" (bitmapWord w k p) (m.bitmapWord p)) ++
  (keys.map fun mk =>
    let st := m.store.positions mk
    let p := posOfKey k mk
    row s!"image {k.fee}: position[{mk.owner % 2 ^ 32},{mk.lower},{mk.upper},{mk.salt}]"
      (positionLiquidity w p, positionLast w p 0, positionLast w p 1) (st.liquidity, st.last0, st.last1))

/-- Balance minus obligations (every position's claim, protocol fees, claim tokens of the
router and the hook), per currency. -/
def slackAt (w : World) (hook : Address) (keys : List (PoolKey × Model.V4Key)) (c : Address) : Int :=
  let owed := (keys.map fun (k, mk) => owedToPosition w c (posOfKey k mk)).sum + protocolFeesAccrued w c +
    claimBalance w c router + claimBalance w c hook
  (balanceOf w c : Int) - owed

def claimNames (hook : Address) : List (String × Nat) :=
  [router, hook].flatMap fun h => [(0 : Address), token].map fun c =>
    (s!"claimBalance", hashSlot (claimOuterPre h c) 0)

/-- The hook case: a hook address and its sessions, from `caseWorld` plus the hook's tokens. -/
structure HCase where
  name : String
  hook : Address
  sessions : List HSession
  /-- Set the protocol-fee controller to the router instead of the sender. -/
  routerController : Bool := false

def hcaseWorld (c : HCase) : World :=
  let w := if c.routerController then
      match runCall initWorld owner manager 0 (callSetController router) with
      | .success _ _ w _ => nextTx w
      | _ => initWorld
    else caseWorld
  withHook (withTokens w c.hook hookFunds) c.hook []

structure Moments where
  instances : Nat := 0
  instanceFails : Nat := 0
  minInstanceSlack : Option (Int × Int) := none
  nonInstances : List String := []

def runHCase (c : HCase) (prelude : World → World := id) : IO Unit := do
  let mut w := prelude (hcaseWorld c)
  let mut ms : MState := {}
  let mut total := 0
  let mut diffs := 0
  let mut mo : Moments := {}
  IO.println s!"=== hook case {c.name}: hook {Bytes.toHex (addrWord c.hook |>.drop 28)}, {c.sessions.length} sessions"
  let mut idx := 0
  for s in c.sessions do
    idx := idx + 1
    let s := match s.dyn with | some f => f w | none => s
    let ran := runHSession w c.hook s
    let mres ← IO.ofExcept (applySteps ms s.steps |>.mapError IO.userError)
    let mut rows : List Row := []
    let mut line := ""
    match ran, mres with
    | .ok posted post es gas rets nEntries, some (ms', (e, t), (pe, pt)) =>
      let pools := ms'.pools
      rows := rows ++ [
        row "posted ether: router + hook = model charges + ledger" (posted[0]! + posted[2]!) e,
        row "posted token: router + hook = model charges + ledger" (posted[1]! + posted[3]!) t,
        row "protocol fees accrued (ether) = model" (protocolFeesAccrued post 0 - protocolFeesAccrued w 0) pe,
        row "protocol fees accrued (token) = model" (protocolFeesAccrued post token - protocolFeesAccrued w token) pt,
        row "locked at the end" (tload manager post unlockedSlot, deltaCount post) (0, 0)] ++ s.extra w post rets
      if let some (he, ht) := s.hookPosted then
        rows := rows ++ [row "posted to the hook (ether, token)" (posted[2]!, posted[3]!) (he, ht)]
      for (sel, n) in s.counts do
        rows := rows ++ [row s!"hook invocations of {sel}" (hookCount post c.hook sel) n]
      for (k, m) in pools do
        let keys := (ms'.keys.filter (·.1 = k)).map (·.2)
        rows := rows ++ imageRowsK k post m keys
      let names := (pools.map fun (k, _) =>
          let keys := (ms'.keys.filter (·.1 = k)).map (·.2)
          namedSlots k (ticksOf keys) (wordsOf k (ticksOf keys)) (keys.map (posOfKey k))).flatten ++
        claimNames c.hook
      let unnamed := ((nameWrites names (managerWrites w post)).filter (·.1 = "?")).map (·.2.1)
      rows := rows ++ [row "writes the layout does not name" unnamed ([] : List Nat)]
      -- the moments
      for en in es do
        let s0 := slackAt en.world c.hook ms'.keys 0
        let s1 := slackAt en.world c.hook ms'.keys token
        if tload manager en.world unlockedSlot = 0 then
          let fails := mo.instanceFails + (if s0 < 0 ∨ s1 < 0 then 1 else 0)
          let mins : Int × Int := match mo.minInstanceSlack with
            | none => (s0, s1)
            | some (a, b) => (min a s0, min b s1)
          mo := { mo with instances := mo.instances + 1, instanceFails := fails, minInstanceSlack := some mins }
        else if en.recipient = c.hook ∧ (en.sel = selAfterAdd ∨ en.sel = selAfterSwap) then
          -- the books at the callback's entry: the positions as they stand then
          let keysNow := ms'.keys
          let t0 := slackAt en.world c.hook keysNow 0
          let t1 := slackAt en.world c.hook keysNow token
          let d0 := delta en.world router 0
          let d1 := delta en.world router token
          let nm := if en.sel = selAfterAdd then "afterAddLiquidity" else "afterSwap"
          mo := { mo with nonInstances := mo.nonInstances ++ [s!"session {idx} ({s.name}): entry of {nm}, unlocked; balance − obligations {t0} / {t1}; router's posted delta then {d0} / {d1}; posted to the router by the end {posted[0]!} / {posted[1]!}"] }
      let e0 := slackAt post c.hook ms'.keys 0
      let e1 := slackAt post c.hook ms'.keys token
      rows := rows ++ [row "solvent at the end (ether)" (decide (0 ≤ e0)) true,
        row "solvent at the end (token)" (decide (0 ≤ e1)) true]
      line := s!"gas {gas}, posted router {(posted[0]!, posted[1]!)} hook {(posted[2]!, posted[3]!)}, {es.length} kept entries of {nEntries}, end slack {e0} / {e1}"
      w := nextTx post
      ms := ms'
    | .reverted out, none =>
      rows := [row "bytecode and model both revert" true true] ++
        (match s.expectSel with
         | some e => [row "revert selector" (calldataSelector out) e]
         | none => [])
      line := s!"reverted (expected), data {Bytes.toHex (out.take 4)}"
    | .reverted out, some _ =>
      rows := [row "bytecode reverts" (s.expectRevert) true] ++
        (match s.expectSel with
         | some e => [row "revert selector" (calldataSelector out) e]
         | none => [])
      line := s!"reverted, model returns; data {Bytes.toHex (out.take 36)}"
      if s.expectRevert then line := line ++ " (expected by the test; the session is undone, the model left as it was)"
    | .ok _ _ _ _ _ _, none => rows := [row "bytecode returns, model reverts" "return" "revert"]
    | .failed m, _ => rows := [row "harness failure" m "none"]
    let bad := rows.filter (!·.ok)
    total := total + rows.length
    diffs := diffs + bad.length
    IO.println s!"  [{idx}] {s.name}: {line}; {rows.length} rows, {bad.length} differ"
    for r in bad do IO.println ("      " ++ r.render)
  IO.println s!"  moments: {mo.instances} locked entries of kept frames, {mo.instanceFails} insolvent, min slack {mo.minInstanceSlack}"
  for n in mo.nonInstances do IO.println ("  non-instance: " ++ n)
  IO.println s!"=== hook case {c.name}: {total} rows, {diffs} differ"
  if diffs > 0 ∨ mo.instanceFails > 0 then throw (IO.userError s!"hook case {c.name}: {diffs} rows differ")

end Blanc.V4.Exec
