import Blanc.Uniswap.V4.Exec.Harness
import Blanc.CL.Model.Ops

/-!
# The lockstep runner: the deployed bytes, the C1 specification and the C2 model, side by side

A **case** is a pool key and a list of actions (`Act`). Each action is its own settled session on
the deployed bytes (`sessionR`: dry, then settled; or the revert it hit), and is applied to the
C2 model (`Blanc.CL.Model`'s `initPool`, `modifyLiquidity`, `swap`, `donate`, `setProtocolFee`).
After each action the rows compare (`actRows`):

* **the amounts**: the `BalanceDelta` the manager returned (negated) with the model's `Charge`;
  the protocol fees the manager accrued (`protocolFeesAccrued`, before and after) with the
  charge's protocol part;
* **the model's image** (`Pool.store`/`Pool.toView`) with the layout readers on the bytecode's
  world: `slot0`'s four fields, active liquidity, both global growths, every touched tick's record,
  every touched bitmap word, every used position's record; and every storage word the session
  wrote is one the layout names;
* **the specification**, on the world before the action: for a swap `Blanc.CL.swap` on
  `poolView` (price, tick, liquidity, both growths, the delta, the protocol amount, every touched
  tick's record) and `swapCredits` (the global growth moved by the credits' sum, each used
  position's growth inside moved by the credits whose start tick is in its range); for a
  liquidity change `modifyLiquidityDelta` for the principal, `feesOwed` for the fees accrued and
  `modifyLiquidityActive`; for a donation `donateCredit`; for `initialize`, `getTickAtSqrtPrice`;
* **both revert**: when the bytecode reverts, the model must (and the specification, for a swap).

After every action the **solvency** check (item 3): on each currency, the manager's balance
against the sum of every used position's `claim` and the protocol's accrued fees (no claim tokens
are minted), with the slack.
-/

namespace Blanc.V4.Exec

open Jaune Blanc.V4 Blanc.Chain Blanc.CL

abbrev MPool := Model.Pool Model.V4Key

/-- An action on the case's pool. Every liquidity change is the router's (`msg.sender`). -/
inductive Act where
  | init (sqrtP : Nat)
  | modify (lo hi : Int) (d : Int) (salt : Nat)
  | swap (zeroForOne : Bool) (amount : Int) (limit : Nat)
  | donate (a0 a1 : Nat)
  | setProtocolFee (packed : Nat)

def Act.describe : Act → String
  | .init p => s!"initialize at {p}"
  | .modify lo hi d s => s!"modifyLiquidity [{lo}, {hi}) by {d} salt {s}"
  | .swap zf a l => s!"swap {if zf then "0->1" else "1->0"} amount {a} limit {l}"
  | .donate a0 a1 => s!"donate {a0}, {a1}"
  | .setProtocolFee p => s!"setProtocolFee {p % 4096}/{p / 4096}"

structure Case where
  name : String
  key : PoolKey
  acts : List Act

/-- What the bytecode did with one action. -/
inductive Ran where
  | ok (rets : List Bytes) (post : World) (gas : Nat)
  | reverted (data : Bytes)
  | failed (msg : String)

/-- A session that may revert: the revert data of a dry run that hit a failing call. -/
def sessionR (w : World) (ops : List Op) : Ran :=
  match runCall w sender router 0 (callUnlock (script ops true)) with
  | .revert out _ =>
    let rets := splitBuffer 4096 out
    if rets.length ≠ ops.length then .reverted out else
    let all := ops ++ settleOps (netDelta ops rets 0) (netDelta ops rets 1)
    match runCall w sender router 0 (callUnlock (script all false)) with
    | .success out gas post _ =>
      let rets := returnsOfOutput out
      if rets.length = all.length then .ok rets post gas
      else .failed s!"settled run returned {rets.length} of {all.length}"
    | .revert out _ => .failed s!"settled run reverted: {Bytes.toHex out}"
    | .halt r => .failed s!"settled run halted: {r}"
    | .fault r => .failed s!"settled run faulted: {r}"
  | .success out _ _ _ => .failed s!"dry run did not revert: {Bytes.toHex out}"
  | .halt r => .failed s!"dry run halted: {r}"
  | .fault r => .failed s!"dry run faulted: {r}"

/-- Run one action on the bytecode. -/
def runAct (k : PoolKey) (w : World) : Act → Ran
  | .init p => sessionR w [mgr (callInitialize k p)]
  | .modify lo hi d s => sessionR w [mgr (callModify k lo hi d s) (delta := true)]
  | .swap zf a l => sessionR w [mgr (callSwap k zf a l) (delta := true)]
  | .donate a0 a1 => sessionR w [mgr (callDonate k a0 a1) (delta := true)]
  | .setProtocolFee p =>
    match runCall w sender manager 0 (callSetProtocolFee k p) with
    | .success _ gas post _ => .ok [] post gas
    | .revert out _ => .reverted out
    | .halt r => .failed s!"halted: {r}"
    | .fault r => .failed s!"faulted: {r}"

def v4key (lo hi : Int) (salt : Nat) : Model.V4Key := ⟨router.toNat, lo, hi, salt⟩
def posOf (k : PoolKey) (mk : Model.V4Key) : Pos := ⟨k, router, TickIndex.ofInt mk.lower, TickIndex.ofInt mk.upper, mk.salt.toU256⟩

def noCharge : Model.Charge := ⟨0, 0, 0, 0⟩

/-- Apply one action to the model: the pool and the charge, or `none` for a revert (or, for a
swap, the outcome when it is not `ok`). -/
def modelAct (k : PoolKey) (m : Option MPool) : Act → Except String (Option (MPool × Model.Charge))
  | .init p => .ok ((Model.initPool k.fee k.tickSpacing p).map (·, noCharge))
  | .modify lo hi d s => .ok (m.bind (Model.modifyLiquidity · (v4key lo hi s) d))
  | .swap zf a l => match m with
    | none => .ok none
    | some m => match Model.swap m ⟨a, zf, l, 0⟩ with
      | .ok o => .ok (some (o.pool, o.charge))
      | .revert => .ok none
      | .outOfFuel => .error "model swap ran out of fuel"
  | .donate a0 a1 => .ok (m.bind (Model.donate · a0 a1))
  | .setProtocolFee p => .ok (m.bind (Model.setProtocolFee · p) |>.map (·, noCharge))

def currencies (k : PoolKey) : Fin 2 → Address := fun i => if i = 0 then k.currency0 else k.currency1

def balanceOf (w : World) (c : Address) : Nat := if c = 0 then etherOf w manager else tokenOf w manager

/-- The compressed word positions of some ticks. -/
def wordsOf (k : PoolKey) (ts : List Int) : List Int :=
  (ts.map fun t => (TickBitmap.position (TickBitmap.compress t k.tickSpacing)).1).eraseDups

/-- The rows the model's image gives against the bytecode's world. -/
def imageRows (k : PoolKey) (w : World) (m : MPool) (ts : List Int) (keys : List Model.V4Key) :
    List Row :=
  let v := m.toView
  [row "image: sqrtPrice" (sqrtPrice w k) v.sqrtPrice, row "image: tick" (tick w k) v.tick,
   row "image: protocolFee" (protocolFee w k) v.protocolFee, row "image: lpFee" (lpFee w k) v.lpFee,
   row "image: liquidity" (liquidity w k) v.liquidity,
   row "image: feeGrowthGlobal0" (feeGrowthGlobal w k 0) v.feeGrowthGlobal0,
   row "image: feeGrowthGlobal1" (feeGrowthGlobal w k 1) v.feeGrowthGlobal1] ++
  (ts.map fun t => row s!"image: ticks[{t}]" (reprStr (tickInfo w k t)) (reprStr (v.ticks t))) ++
  ((wordsOf k ts).map fun p => row s!"image: tickBitmap[{p}]" (bitmapWord w k p) (m.bitmapWord p)) ++
  (keys.map fun mk =>
    let st := m.store.positions mk
    let p := posOf k mk
    row s!"image: position[{mk.lower},{mk.upper},{mk.salt}]"
      (positionLiquidity w p, positionLast w p 0, positionLast w p 1)
      (st.liquidity, st.last0, st.last1))

/-- The specification's rows for one action, from the world before (`w`) and after (`w'`). -/
def specRows (k : PoolKey) (w w' : World) (rets : List Bytes) (ts : List Int)
    (keys : List Model.V4Key) : Act → List Row
  | .init p =>
    [row "spec: initialize returns getTickAtSqrtPrice" (wrapI 256 (wordAt rets[0]! 0))
      ((TickMath.getTickAtSqrtPrice p).getD 0)]
  | .modify lo hi d s =>
    let p := posOf k (v4key lo hi s)
    let cd := wordAt rets[0]! 0
    let fa := wordAt rets[0]! 32
    let principal := modifyLiquidityDelta (tick w k) lo hi (sqrtPrice w k) d
    let fees (i : Fin 2) : Nat := feesOwed (positionLast w' p i) (positionLast w p i) (positionLiquidity w p)
    [row "spec: principal = modifyLiquidityDelta"
      (some (balanceDeltaPart cd 0 - balanceDeltaPart fa 0, balanceDeltaPart cd 1 - balanceDeltaPart fa 1))
      principal,
     row "spec: feesAccrued = feesOwed" (balanceDeltaPart fa 0, balanceDeltaPart fa 1)
      ((fees 0 : Int), (fees 1 : Int)),
     row "spec: active = modifyLiquidityActive" (some (liquidity w' k))
      (modifyLiquidityActive (tick w k) lo hi (liquidity w k) d)]
  | .swap zf a l =>
    match swap (poolView w k) ⟨a, zf, l, 0⟩ with
    | .ok r =>
      let dw := wordAt rets[0]! 0
      let inSide : Fin 2 := if zf then 0 else 1
      let sumIn (P : Int → Bool) : Nat :=
        (r.credits.filter (P ·.tick)).foldl (fun acc c => addW acc c.growth.toNat) 0
      [row "spec: swap price" (sqrtPrice w' k) r.view.sqrtPrice,
       row "spec: swap tick" (tick w' k) r.view.tick,
       row "spec: swap liquidity" (liquidity w' k) r.view.liquidity,
       row "spec: swap feeGrowthGlobal0" (feeGrowthGlobal w' k 0) r.view.feeGrowthGlobal0,
       row "spec: swap feeGrowthGlobal1" (feeGrowthGlobal w' k 1) r.view.feeGrowthGlobal1,
       row "spec: swap delta" (balanceDeltaPart dw 0, balanceDeltaPart dw 1) r.delta,
       row "spec: swap protocol amount"
         (protocolFeesAccrued w' (currencies k inSide) - protocolFeesAccrued w (currencies k inSide))
         r.amountToProtocol,
       row "spec: swapCredits sum = global growth moved"
         (subW (feeGrowthGlobal w' k inSide) (feeGrowthGlobal w k inSide)) (sumIn fun _ => true)] ++
      (ts.map fun t => row s!"spec: swap ticks[{t}]" (reprStr (tickInfo w' k t)) (reprStr (r.view.ticks t))) ++
      ((keys.filter fun mk => 0 < positionLiquidity w (posOf k mk)).map fun mk =>
        row s!"spec: credits in [{mk.lower},{mk.upper}) = growth inside moved"
        (subW (feeGrowthInsideAt w' k inSide mk.lower mk.upper) (feeGrowthInsideAt w k inSide mk.lower mk.upper))
        (sumIn fun t => decide (mk.lower ≤ t ∧ t < mk.upper)))
    | .revert => [row "spec: swap reverts" "no" "yes"]
    | .outOfFuel => [row "spec: swap fuel" "out" "enough"]
  | .donate a0 a1 =>
    let dw := wordAt rets[0]! 0
    let g (i : Fin 2) : Nat :=
      match donateCredit (poolView w k) a0 a1 i with
      | some c => addW (feeGrowthGlobal w k i) c.growth.toNat
      | none => 0
    [row "spec: donate growth 0 = donateCredit" (feeGrowthGlobal w' k 0) (g 0),
     row "spec: donate growth 1 = donateCredit" (feeGrowthGlobal w' k 1) (g 1),
     row "spec: donate delta" (balanceDeltaPart dw 0, balanceDeltaPart dw 1) (-(a0 : Int), -(a1 : Int))]
  | .setProtocolFee p => [row "spec: protocol fee stored" (protocolFee w' k) p]

/-- The solvency check: balance, obligations (claims plus protocol fees), and slack, per side. -/
def solvency (k : PoolKey) (w : World) (keys : List Model.V4Key) (i : Fin 2) : Nat × Nat × Int :=
  let c := currencies k i
  let owed := (keys.map fun mk => owedToPosition w c (posOf k mk)).sum + protocolFeesAccrued w c
  let bal := balanceOf w c
  (bal, owed, (bal : Int) - owed)

def ticksOf (keys : List Model.V4Key) : List Int :=
  (keys.map fun mk => [mk.lower, mk.upper]).flatten.eraseDups

/-- The world every case starts from: `initWorld` with the protocol-fee controller set to
`sender` by the owner. -/
def caseWorld : World :=
  match runCall initWorld owner manager 0 (callSetController sender) with
  | .success _ _ w _ => nextTx w
  | _ => initWorld

structure CaseResult where
  rows : Nat
  diffs : Nat
  minSlack0 : Option Int
  minSlack1 : Option Int
  gas : Nat

/-- Run a case, printing one line per action and every differing row. Throws on a difference
unless `allowDiff`. -/
def runCase (c : Case) (allowDiff := false) (verbose := false) : IO CaseResult := do
  let k := c.key
  let mut w := caseWorld
  let mut m : Option MPool := none
  let mut keys : List Model.V4Key := []
  let mut total := 0
  let mut diffs := 0
  let mut gasAll := 0
  let mut ms0 : Option Int := none
  let mut ms1 : Option Int := none
  IO.println s!"=== case {c.name}: key fee {k.fee} spacing {k.tickSpacing.val}, {c.acts.length} actions"
  let mut idx := 0
  for a in c.acts do
    idx := idx + 1
    if let .modify lo hi _ s := a then
      if !keys.contains (v4key lo hi s) then keys := keys ++ [v4key lo hi s]
    let ts := ticksOf keys
    let ran := runAct k w a
    let mres ← IO.ofExcept (modelAct k m a |>.mapError IO.userError)
    let (rows, line, w', m') : List Row × String × World × Option MPool := match ran, mres with
      | .ok rets post gas, some (m', ch) =>
        let dw := if rets.isEmpty then 0 else wordAt rets[0]! 0
        let isDelta := match a with | .modify .. | .swap .. | .donate .. => true | _ => false
        let amountRows :=
          (if isDelta then
            [row "amount 0 = model charge" (-(balanceDeltaPart dw 0)) ch.amount0,
             row "amount 1 = model charge" (-(balanceDeltaPart dw 1)) ch.amount1] else []) ++
          [row "protocol fees accrued 0 = model charge"
              (protocolFeesAccrued post k.currency0 - protocolFeesAccrued w k.currency0) ch.protocol0,
           row "protocol fees accrued 1 = model charge"
              (protocolFeesAccrued post k.currency1 - protocolFeesAccrued w k.currency1) ch.protocol1]
        let names := namedSlots k ts (wordsOf k ts) (keys.map (posOf k))
        let unnamed := ((nameWrites names (managerWrites w post)).filter (·.1 = "?")).map (·.2.1)
        let rows := amountRows ++ [row "writes the layout does not name" unnamed ([] : List Nat)] ++
          imageRows k post m' ts keys ++ specRows k w post rets ts keys a
        (rows, s!"gas {gas}, returned {(balanceDeltaPart dw 0, balanceDeltaPart dw 1)}", nextTx post, some m')
      | .reverted out, none =>
        let specRev := match a with
          | .swap zf am l => match swap (poolView w k) ⟨am, zf, l, 0⟩ with
            | .revert => [row "spec: swap reverts too" true true]
            | _ => [row "spec: swap reverts too" false true]
          | _ => []
        (row "bytecode and model both revert" true true :: specRev,
          s!"reverted (expected), data {Bytes.toHex (out.take 4)}", w, m)
      | .reverted out, some _ =>
        ([row "bytecode reverts, model returns" s!"revert {Bytes.toHex out}" "return"], "REVERT", w, m)
      | .ok _ _ _, none => ([row "bytecode returns, model reverts" "return" "revert"], "RETURN", w, m)
      | .failed msg, _ => ([row "harness failure" msg "none"], "FAILED", w, m)
    w := w'
    m := m'
    let gas := match ran with | .ok _ _ g => g | _ => 0
    gasAll := gasAll + gas
    let (b0, o0, s0) := solvency k w keys 0
    let (b1, o1, s1) := solvency k w keys 1
    let solvRows := [row "solvent 0 (balance ≥ claims + protocol fees)" (decide (o0 ≤ b0)) true,
      row "solvent 1 (balance ≥ claims + protocol fees)" (decide (o1 ≤ b1)) true]
    let rows := rows ++ solvRows
    ms0 := some (match ms0 with | none => s0 | some x => min x s0)
    ms1 := some (match ms1 with | none => s1 | some x => min x s1)
    total := total + rows.length
    let bad := rows.filter (!·.ok)
    diffs := diffs + bad.length
    IO.println s!"  [{idx}] {a.describe}: {line}; {rows.length} rows, {bad.length} differ; slack {s0} / {s1}"
    if verbose then
      IO.println s!"      balance {b0} / {b1}, obligations {o0} / {o1}"
    for r in bad do IO.println ("      " ++ r.render)
  IO.println s!"=== case {c.name}: {total} rows, {diffs} differ, min slack {ms0} / {ms1}, gas {gasAll}"
  if diffs > 0 && !allowDiff then throw (IO.userError s!"case {c.name}: {diffs} rows differ")
  return ⟨total, diffs, ms0, ms1, gasAll⟩

end Blanc.V4.Exec
