import Blanc.Uniswap.V4.Exec.CountercaseCheck
import Blanc.Uniswap.V4.Exec.WitnessWithdrawal

/-!
# The second review's countercases 1 and 5, run on the position manager

Goal rule 4.1.14. The second review of 2026-12-10 (points 1 and 5) described two scenarios that make
the morning drafts of the withdrawal statements false. This module runs both in Jaune, on the
deployed position manager (`Posm.code` at `Posm.addr`) and the deployed manager in the constructed
world of `Exec/WitnessWithdrawal.lean`, with small callers written here as bytecode, and evaluates
on what ran the old definitions (local copies as of `ad0c712f8^1`) and the repaired ones, through
the checks of `Exec/CountercaseCheck.lean`, each proved equal to its definition. Nothing here is
deployed anywhere: it is a test of statements inside the formal model.

**Countercase 1: the in-call withdrawal's caller.** Position `1` is the owner's (`testEOA`). Its
subscriber `subRevoke` is an operator of the owner (the owner's side), and the owner has approved
the relay (`Exec/WitnessWithdrawal.lean`'s `relay`, the harness's hook code replaying its input)
for it. The owner's transaction asks the relay to call the position manager with the withdrawal
request (`requestFor`: for a subscribed position, `multicall[unsubscribe, decrease and take]`). The
position manager removes the subscriber and tells it (`notifyUnsubscribe`); the subscriber calls
`approve(0, 1)`, which keeps the owner, the liquidity and the subscriber flag; the decrease then
refuses the relay, which is no longer approved, and the call reverts. On that call:

* (a) `ReadyAtOld` holds where the call starts (the relay is approved there), and so do the other
  premises of the old call statement that a run can show (`Asks` but its gas part, `PlainAt`,
  `UntouchedInside`): the subscriber's `approve` is a call by an account that may act on the
  position, and it `Keeps` it;
* (b) the old conclusion fails: the call reverts, and `WithdrawnIn` on `CallMade.kept` is false;
* (c) the repaired `ReadyAt` is false, at its part 3 alone (the caller is not the owner).

Controls: (1a) the same call on position `2`, whose subscriber accepts and does nothing (`subOk`):
`ReadyAtOld` holds and the call succeeds with `WithdrawnIn`, so it is the subscriber's `approve`
that makes (b) fail; the repaired `ReadyAt` is false here too (a caller that is only approved is
outside it). (1b) position `3`, subscriber `subRevoke`, the relay approved, withdrawn by the owner
itself in its own transaction: the subscriber's `approve(0, 3)` runs and succeeds, the old and the
repaired `ReadyAt` both hold, and the call succeeds with `WithdrawnIn`.

**Countercase 5: what `ALMProxy`'s conclusion reads.** `oRev` stands in for `ALMProxy`: a contract
of 57 bytes written here, not `ALMProxy`'s code. The definition under test reads the trace of the
outer call, not the proxy's code. Called from outside, `oRev` calls itself with the same data and
ignores the result, then stops (it catches the failure and returns successfully). Called by itself,
it forwards the data to the position manager and then reverts. Position `4` is `oRev`'s. The owner's
transaction sends `oRev` the withdrawal request for `4`. On the transaction's own call (`outer`):

* the old `WithdrawnThrough` (`WithdrawnThroughOld`, over `callsTried`) holds: the position
  manager's call by `oRev` succeeded and made the withdrawal, and the outer call succeeded;
* the repaired `WithdrawnThrough` (over `everywhere [outer.made.kept]`) is false: the self-call
  failed, so nothing it did is kept, and position `4`'s liquidity and the recipient's balances are
  as before the transaction.

Control: `oKeep`, the same code with `STOP` in place of the inner `REVERT`, on position `5`: both
the old and the repaired `WithdrawnThrough` hold.

Not evaluated, as in `Exec/WitnessWithdrawal.lean`: the history premises, the gas parts of `Asks`,
and `CurrenciesBehave` but `BelowLimit`. Every check and control is run at build time: a check that
fails stops the module.
-/

namespace Blanc.V4.Witness.Countercase

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline
  Blanc.V4.Witness.Withdrawal
open Blanc.V4.Witness.Additions (ownCallsC)

/-! ### Accounts and code -/

/-- A subscriber that is an operator of the owner and, when told of its removal, withdraws the
approval of the position it is told about. -/
def subRevoke : Address := Nat.toAddress 0x5ab00003
/-- The outer caller of countercase 5, standing in for `ALMProxy`; its inner frame reverts. -/
def oRev : Address := Nat.toAddress 0x0c0de001
/-- The control's outer caller: the same code, its inner frame stops. -/
def oKeep : Address := Nat.toAddress 0x0c0de002

def selApprove : Nat := selector "approve(address,uint256)"

/-- The position manager's address as 20 bytes. -/
def posmBytes : List UInt8 := (addrWord Posm.addr).drop 12

/-- `PUSH0 CALLDATALOAD PUSH1 e0 SHR PUSH4 notifyUnsubscribe EQ PUSH1 0f JUMPI STOP JUMPDEST`, then
`PUSH4 approve PUSH1 e0 SHL PUSH0 MSTORE` (the selector at memory 0), `PUSH0 PUSH1 04 MSTORE`
(spender 0), `PUSH1 04 CALLDATALOAD PUSH1 24 MSTORE` (the position it is told about), `PUSH0 PUSH0
PUSH1 44 PUSH0 PUSH0 PUSH20 posm GAS CALL POP STOP`: on `notifyUnsubscribe(t)` it calls
`approve(0, t)` on the position manager; on anything else it stops. -/
def subRevokeCode : ByteArray :=
  ⟨(([0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x63] ++ ((wordOf selNotifyUnsubscribe).drop 28) ++
    [0x14, 0x60, 0x0f, 0x57, 0x00, 0x5b, 0x63] ++ ((wordOf selApprove).drop 28) ++
    [0x60, 0xe0, 0x1b, 0x5f, 0x52, 0x5f, 0x60, 0x04, 0x52, 0x60, 0x04, 0x35, 0x60, 0x24, 0x52,
      0x5f, 0x5f, 0x60, 0x44, 0x5f, 0x5f, 0x73] ++ posmBytes ++ [0x5a, 0xf1, 0x50, 0x00]) :
      List UInt8).toArray⟩

/-- `CALLER ADDRESS EQ PUSH1 14 JUMPI`; from outside: `CALLDATASIZE PUSH0 PUSH0 CALLDATACOPY PUSH0
PUSH0 CALLDATASIZE PUSH0 PUSH0 ADDRESS GAS CALL POP STOP` (calls itself with its data, ignores the
result, stops); from itself: `JUMPDEST CALLDATASIZE PUSH0 PUSH0 CALLDATACOPY PUSH0 PUSH0 CALLDATASIZE
PUSH0 PUSH0 PUSH20 posm GAS CALL POP`, then `PUSH0 PUSH0 REVERT` when `reverts`, else `STOP`. -/
def outerCode (reverts : Bool) : ByteArray :=
  ⟨(([0x33, 0x30, 0x14, 0x60, 0x14, 0x57,
      0x36, 0x5f, 0x5f, 0x37, 0x5f, 0x5f, 0x36, 0x5f, 0x5f, 0x30, 0x5a, 0xf1, 0x50, 0x00,
      0x5b, 0x36, 0x5f, 0x5f, 0x37, 0x5f, 0x5f, 0x36, 0x5f, 0x5f, 0x73] ++ posmBytes ++
      [0x5a, 0xf1, 0x50] ++ (if reverts then [0x5f, 0x5f, 0xfd] else [0x00])) : List UInt8).toArray⟩

#guard selApprove = 0x095ea7b3
#guard posmBytes.length = 20
#guard subRevokeCode.size = 67
#guard (outerCode true).size = 57
-- the jump targets are `JUMPDEST`s
#guard subRevokeCode.data[0x0f]! = 0x5b
#guard (outerCode true).data[0x14]! = 0x5b

def approveData (spender : Address) (t : Nat) : Bytes := sel4 "approve(address,uint256)" ++ a32 spender ++ w32 t
def operatorData (op : Address) : Bytes := sel4 "setApprovalForAll(address,bool)" ++ a32 op ++ w32 1

/-- The calls to the position manager's `approve` by `sub` in `items`, with whether each
succeeded. -/
def approvesBy (sub : Address) (items : List Item) : List Bool :=
  (everywhere items).filterMap fun
    | .call made _ _ =>
      if sentBy made == sub && made.message.context.recipient == Posm.addr &&
          calldataSelector made.message.context.calldata == selApprove then
        some (succeeded made.result)
      else none
    | .step _ => none

def partsOf (parts : List (String × Bool)) : String :=
  ", ".intercalate (parts.map fun (n, b) => s!"{n} {if b then "ok" else "NO"}")

/-! ### Countercase 1: the relay's withdrawal -/

/-- The owner's transaction asks the relay to call the position manager with the withdrawal of
`ask` from `held`. Returns the call (found among those tried), whether the relay is approved where
it starts, and the state after. -/
def relayRun (σ : State) (held : Holding) (ask : Ask) :
    IO (CallTried × TopLevel.Execution × State) := do
  let req := requestFor held ask.amount ask.recipient noDeadline
  let tx := withdrawalTx σ (script [{ target := Posm.addr, data := req }] false) relay
  let landing ← IO.ofExcept ((landingOf (histOf σ)).mapError IO.userError)
  let r ← IO.ofExcept ((runTx landing tx).mapError IO.userError)
  let found := (ownCall r.execution :: callsTriedC [] (tried r.execution.run)).attach.filter fun c =>
    decide (c.1.made.call.message.context.calldata = req)
  match found with
  | [⟨c, hc⟩] =>
    have _tried : TriedInNext landing tx r.admitted r.execution c :=
      ⟨r.admittedNext, r.isRun, by rw [← callsTriedC_eq]; exact hc⟩
    check (sentBy c.made.call == relay && c.before.length > 0)
      "TriedInNext: the call carrying the request is the relay's, inside the transaction"
    pure (c, r.execution, r.post)
  | _ => throw (IO.userError s!"{found.length} calls carry the request")

/-- What is checked of a withdrawal call `c` on both statements' readings. -/
def premisesOld (c : CallTried) (held : Holding) (ask : Ask) (depth : Nat) : IO Unit := do
  check (readyAtOldB c.made.call.start held (sentBy c.made.call))
    "(a) ReadyAtOld where the call starts (readyAtOldB_iff)"
  check (asksB held ask depth c.made.call) "Asks (but its gas part)"
  check (plainAtB c.made.call.start ask.recipient) "PlainAt the recipient"
  check (untouchedInsideB held.t (attemptC c.made)) "UntouchedInside on attempt"

/-! ### The runs -/

#eval show IO Unit from do
  let w := Additions.withPosm initWorld
  let w := withAccount w testEOA 0 (10 ^ 24) ByteArray.empty
  let w := withAccount w recipientR 1 0 ByteArray.empty
  let w := withAccount w relay 1 0 hookCode
  let w := withAccount w subOk 1 0 subOkCode
  let w := withAccount w subRevoke 1 0 subRevokeCode
  let w := withAccount w oRev 1 0 (outerCode true)
  let w := withAccount w oKeep 1 0 (outerCode false)
  let w ← Additions.sessionOn w [mgr (callInitialize Additions.keyA Additions.sqrt0)]
  let w ← mintTo w (tickIx (-600)) (tickIx 1200) testEOA  -- 1: countercase 1, subRevoke
  let w ← mintTo w (tickIx (-600)) (tickIx 1200) testEOA  -- 2: control 1a, subOk
  let w ← mintTo w (tickIx (-600)) (tickIx 1200) testEOA  -- 3: control 1b, subRevoke, owner withdraws
  let w ← mintTo w (tickIx (-600)) (tickIx 1200) oRev     -- 4: countercase 5
  let w ← mintTo w (tickIx (-600)) (tickIx 1200) oKeep    -- 5: control 5
  check (nextPositionNumber w == (6 : Nat).toU256) "five positions minted"
  let w ← callFrom w testEOA Posm.addr (operatorData subRevoke)
  let w ← callFrom w testEOA Posm.addr (subscribeData 1 subRevoke)
  let w ← callFrom w testEOA Posm.addr (subscribeData 2 subOk)
  let w ← callFrom w testEOA Posm.addr (subscribeData 3 subRevoke)
  let w ← callFrom w testEOA Posm.addr (approveData relay 1)
  let w ← callFrom w testEOA Posm.addr (approveData relay 2)
  let w ← callFrom w testEOA Posm.addr (approveData relay 3)
  check (approvedOrOwnerB w subRevoke 1 && Lp.subscriber w 1 == subRevoke && Lp.subscriber w 2 == subOk &&
      Lp.subscriber w 3 == subRevoke && [1, 2, 3].all (fun t => Lp.approved w (t : Nat).toU256 == relay))
    "subRevoke is an operator of the owner; subscribers set; the relay approved for 1, 2, 3"
  let σ := w.state
  let ask (x : Nat) : Ask := Ask.canonical x recipientR ⟨0, 0⟩
  -- Countercase 1
  IO.println "== countercase 1: the relay (approved, not the owner) withdraws position 1; the subscriber withdraws the approval while it is told"
  let h1 := holdingAt (stateWorld σ) 1
  let a1 := ask (L / 2)
  check (h1.owner == testEOA && h1.subscribed && h1.liquidity == L) "position 1 read: the owner's, subscribed, 10^18"
  let (c, ex, σ) ← relayRun σ h1 a1
  let w0 := c.made.call.start
  check (Lp.approved w0 1 == relay && h1.owner != relay) "(a) where the call starts the relay is approved for 1 and is not its owner"
  premisesOld c h1 a1 1018
  check (approvesBy subRevoke [allTried ex] == [true])
    "the subscriber's approve(0, 1), made while it is told, ran and succeeded"
  check (!succeeded c.made.call.result) s!"(b) the call reverts ({Additions.describe c.made.call.result})"
  check (!withdrawnInB books h1 a1 c.made.call.result (keptC c.made))
    "(b) WithdrawnIn on CallMade.kept is false: the old conclusion fails (withdrawnInB_iff)"
  check (Lp.liquidity (stateWorld σ) 1 == L) "(b) position 1 still holds 10^18 after the transaction"
  IO.println s!"  repaired ReadyAt parts: {partsOf (readyAtParts c h1 (sentBy c.made.call))}"
  check (!readyAtB c h1 (sentBy c.made.call)) "(c) the repaired ReadyAt is false (readyAtB_iff)"
  check ((((readyAtParts c h1 (sentBy c.made.call)).filter fun p => !p.2).map (·.1)) == ["3 caller owns"])
    "(c) at its part 3 alone: the caller is not the owner"
  -- Control 1a
  IO.println "== control 1a: the same call on position 2, whose subscriber accepts and does nothing"
  let h2 := holdingAt (stateWorld σ) 2
  let (c, ex, σ) ← relayRun σ h2 a1
  premisesOld c h2 a1 1018
  check (approvesBy subRevoke [allTried ex] == [] && approvesBy subOk [allTried ex] == []) "no approve is made inside"
  check (succeeded c.made.call.result) "the call succeeds"
  check (withdrawnInB books h2 a1 c.made.call.result (keptC c.made)) "WithdrawnIn on CallMade.kept"
  check (!readyAtB c h2 (sentBy c.made.call)) "the repaired ReadyAt is false (the caller is only approved)"
  -- Control 1b
  IO.println "== control 1b: position 3, subscriber subRevoke, the relay approved; the owner withdraws in its own transaction"
  let h3 := holdingAt (stateWorld σ) 3
  let tx := withdrawalTx σ (requestFor h3 a1.amount a1.recipient noDeadline)
  let landing ← IO.ofExcept ((landingOf (histOf σ)).mapError IO.userError)
  let r ← IO.ofExcept ((runTx landing tx).mapError IO.userError)
  let c := ownCall r.execution
  check (readyAtOldB c.made.call.start h3 (sentBy c.made.call)) "ReadyAtOld where the call starts"
  check (readyAtB c h3 (sentBy c.made.call)) "the repaired ReadyAt where the call starts"
  check (approvesBy subRevoke [allTried r.execution] == [true] && Lp.approved (stateWorld r.post) 3 == 0)
    "the subscriber's approve(0, 3) ran and succeeded; the relay is no longer approved"
  check (succeeded c.made.call.result) "the call succeeds"
  check (withdrawnInB books h3 a1 c.made.call.result (keptC c.made)) "WithdrawnIn on CallMade.kept"
  let σ := r.post
  -- Countercase 5
  for (name, o, t, reverts) in [("countercase 5", oRev, (4 : Nat), true), ("control 5", oKeep, 5, false)] do
    IO.println s!"== {name}: the owner's transaction sends {if reverts then "oRev" else "oKeep"} the withdrawal request for position {t}; its inner frame {if reverts then "reverts" else "stops"}"
    let wb := stateWorld σ
    let h := holdingAt wb t.toU256
    check (h.owner == o && !h.subscribed && h.liquidity == L) s!"position {t} read: {if reverts then "oRev" else "oKeep"}'s, 10^18"
    let a := ask (L / 2)
    let tx := withdrawalTx σ (requestFor h a.amount a.recipient noDeadline) o
    let landing ← IO.ofExcept ((landingOf (histOf σ)).mapError IO.userError)
    let r ← IO.ofExcept ((runTx landing tx).mapError IO.userError)
    let outer := ownCall r.execution
    let posmCalls := (callsTriedC outer.before outer.made.inside).filter fun i =>
      sentBy i.made.call == o && i.made.call.message.context.recipient == Posm.addr
    check (posmCalls.length == 1 && posmCalls.all fun i => succeeded i.made.call.result)
      "one call tried inside, by the outer account to the position manager, and it succeeded"
    let selfCalls := (callsTriedC outer.before outer.made.inside).filter fun i =>
      sentBy i.made.call == o && i.made.call.message.context.recipient == o
    check (selfCalls.length == 1 && selfCalls.all fun i => succeeded i.made.call.result == !reverts)
      s!"the self-call {if reverts then "reverts" else "succeeds"}"
    check (succeeded outer.made.call.result) "the outer call succeeds"
    check (withdrawnThroughOldB books h a outer o) "the old WithdrawnThrough holds (withdrawnThroughOldB_iff)"
    let post := stateWorld r.post
    if reverts then
      check (!withdrawnThroughB books h a outer o) "the repaired WithdrawnThrough is false (withdrawnThroughB_iff)"
      check (Lp.liquidity post t.toU256 == L && etherOf post recipientR == etherOf wb recipientR &&
          tokenOf post recipientR == tokenOf wb recipientR)
        "position 4 still holds 10^18 and the recipient was paid nothing, after the transaction"
    else
      check (withdrawnThroughB books h a outer o) "control: the repaired WithdrawnThrough holds"
      check (Lp.liquidity post t.toU256 == L / 2) "control: position 5 then holds 5 * 10^17"
  IO.println "== countercases 1 and 5: the old drafts are false on the runs, the repaired ones exclude them, and every control bites"

end Blanc.V4.Witness.Countercase
