import Blanc.Composition.Uniswap.V4.Exec.TokenCountercaseCheck
import Blanc.Composition.Uniswap.V4.Exec.WitnessReview2Setup

/-!
# The second review's countercases 6 and 7, run on stand-in token contracts

Goal rule 4.1.14. The second review of 2026-12-10 (`reports/v4-second-review-verdict-20261210.md`,
§6 and §7) found the token statements (`Headline/TokenTheorems.lean`) false as first drafted. This
module runs the two scenarios in Jaune and evaluates the checks of `Exec/TokenCountercaseCheck.lean`
on what ran. Nothing here is deployed or sent anywhere, and no real token code is used.

**The stand-ins.** Every contract below is a minimal bytecode written in this file:

* `proxyCode`, at the real USDC address `usdc` (the one address this file installs bytes at): a
  proxy that delegate-calls the implementation in its implementation slot, and, for the selector
  `upgradeToAndCall(address,bytes)`, installs the implementation named in the first argument, calls
  itself with the 32-byte payload, and puts the old implementation back before it returns.
* `transferImplCode`, at `standinImpl` (a stand-in address, not `usdcImpl`): a balance transfer
  that debits `manager` and credits the recipient, with balances at the slot named by the account's
  address (the harness token's layout, `Exec/Harness.lean`).
* `markCode`, at `evilImpl`: writes `1` at slot `0x99` and stops.
* `payerCode`, at `payerP` and `payerQ`: a paying contract that passes its calldata to USDC.
* The owner's signed transactions come from `testEOA`, the test key of `Exec/WitnessHistory.lean`.

The run tests how the definitions read a trace. A stand-in does not satisfy `UsdcRead` or
`WethGiven`, which fix the real bytes, and nothing here is a claim about the real tokens' code.

**Countercase 6: a delegate-call fragment of a token payment.** `payerP` calls `transfer` on `usdc`
(a `CALL`, so the payment enters the token), the proxy delegate-calls `standinImpl` (the call `c`),
which debits `manager`. The rule-2 part of `TokenBehaves` (`FallsOnlyInUse`, over the changes of
world, `rule2OnB`) holds for the whole payment, because the debit happens inside a use of the
token (`payerP` is approved by the manager). Taken alone, `c` starts with no use recorded, and the
same check fails. `TriedOutside usdc` holds of the payment and fails of `c` (`noFrameInProgressB`):
`c` is made by the proxy's frame, which runs as USDC. The review's old form, "any call tried", is
false on this run, since `c` is tried (`TriedInNext`) and fails rule 2. Control: `payerQ`, not
approved, pays the same way and the rule-2 check fails on the whole payment.
Not checked: `TokenBehaves`'s other parts, which need a history with blocks (`KeepsRulesToCall`,
`TokenPaysOut`, `BelowLimit`).

**Countercase 7: USDC's configuration.** The admin, `testEOA` (a test key, since the real admin's key
is not available: the admin is the account that sends the transaction here), sends
`upgradeToAndCall(evilImpl, payload)` to `usdc`. The proxy installs `evilImpl`, calls itself with the
payload, which runs `evilImpl`'s code as USDC (marking slot `0x99`), and restores `standinImpl`
before the call returns. The old `KeepsUsdcInOrder` (local copy `keepsInOrderAtB`, with the
implementation and the admin as parameters) holds, since the outer call starts and ends wired as
`standinImpl` with `testEOA` as admin. The repaired `UsdcAdminSilent`'s nonce part is false: the
admin's nonce is 4 where the call starts and 3 in the state the reading is at. Control: the admin is
`quietAdmin` (nonce 3, no code) and `testEOA` sends an ordinary transfer; the nonce part holds, the
old statement holds, and the transfer is paid. Not checked: the block part of `UsdcAdminSilent`
(`PlainAtBlockEnd` and the index `freshAt`), since the history is empty; `NonceSilentAt` reads the
state the landing starts from, which is the history's state. Not checked: the `SignatureChecker`
library's bytes (`UsdcRead`'s part 4), a premise on bytes with no run to execute.

Every check is run at build time: a check that fails stops the module.
-/

namespace Blanc.V4.Witness.TokenCountercase

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline
  Blanc.V4.Witness.Withdrawal

/-! ### Accounts and code -/

/-- The payer of countercase 6, approved by the manager for the token. -/
def payerP : Address := Nat.toAddress 0xa1100001
/-- A payer that is not approved: the control of countercase 6. -/
def payerQ : Address := Nat.toAddress 0xa1100002
/-- The implementation the proxy runs in both countercases (a stand-in, not `usdcImpl`). -/
def standinImpl : Address := Nat.toAddress 0x1a0001
/-- The implementation installed by the admin in countercase 7. -/
def evilImpl : Address := Nat.toAddress 0xe711
/-- The admin of the control of countercase 7: a plain account that sends nothing. -/
def quietAdmin : Address := Nat.toAddress 0xad0c0001

/-- The storage slot of the allowance from the manager to `a`: a key no balance uses. -/
def allowSlot (a : Address) : Nat := 2 ^ 200 + a.toU256.toNat

/-- `PUSH32 x`. -/
def pushW (x : Nat) : List UInt8 := 0x7f :: wordOf x
/-- `PUSH20 a`. -/
def pushA (a : Address) : List UInt8 := 0x73 :: (addrWord a).drop 12

def upgSel : Nat := selector "upgradeToAndCall(address,bytes)"

/-- The stand-in proxy at `usdc`.

Dispatch (offsets 0 to 13): if the selector is `upgradeToAndCall` jump to `0x42`.
Delegate (offsets 14 to 65): copy the calldata, delegate-call the implementation in the
implementation slot with it, return what it returned.
Upgrade (from `0x42`): save the implementation slot, set it to the first argument, call the proxy
itself with the calldata from offset `0x24` (the payload), then restore the saved implementation
and stop. -/
def proxyCode : ByteArray :=
  ⟨(([0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x63] ++ ((wordOf upgSel).drop 28) ++ [0x14, 0x60, 0x42, 0x57] ++
    [0x36, 0x5f, 0x5f, 0x37, 0x5f, 0x5f, 0x36, 0x5f] ++ pushW usdcImplSlot ++
    [0x54, 0x5a, 0xf4, 0x50, 0x3d, 0x5f, 0x5f, 0x3e, 0x3d, 0x5f, 0xf3] ++
    [0x5b] ++ pushW usdcImplSlot ++ [0x54, 0x60, 0x04, 0x35] ++ pushW usdcImplSlot ++
    [0x55, 0x5f, 0x5f, 0x60, 0x24, 0x36, 0x03, 0x80, 0x60, 0x24, 0x5f, 0x37, 0x5f, 0x5f, 0x30,
      0x5a, 0xf1, 0x50] ++ pushW usdcImplSlot ++ [0x55, 0x00]) : List UInt8).toArray⟩

/-- The stand-in implementation: `transfer(to, amount)` debits the manager's slot and credits
`to`'s slot, in the proxy's storage. -/
def transferImplCode : ByteArray :=
  ⟨(([0x60, 0x24, 0x35, 0x73] ++ (addrWord manager).drop 12 ++ [0x54, 0x81, 0x90, 0x03, 0x73] ++
    (addrWord manager).drop 12 ++ [0x55, 0x60, 0x04, 0x35, 0x80, 0x54, 0x82, 0x01, 0x90, 0x55, 0x00]) :
      List UInt8).toArray⟩

/-- The attacker's implementation: writes `1` at slot `0x99`, then stops. -/
def markCode : ByteArray := ⟨([0x60, 0x01, 0x60, 0x99, 0x55, 0x00] : List UInt8).toArray⟩

/-- A paying contract: passes its calldata to `usdc` with a `CALL` of no value, then stops. -/
def payerCode : ByteArray :=
  ⟨(([0x36, 0x5f, 0x5f, 0x37, 0x5f, 0x5f, 0x36, 0x5f, 0x5f] ++ pushA usdc ++ [0x5a, 0xf1, 0x50, 0x00]) :
      List UInt8).toArray⟩

#guard proxyCode.data[66]! = 0x5b
#guard (wordOf upgSel).length = 32
#guard transferImplCode.size = 60
#guard markCode.size = 6

/-- The calldata of a payment of `amt` to `r`: `transfer(address,uint256)`. -/
def payData (r : Address) (amt : Nat) : Bytes := sel4 "transfer(address,uint256)" ++ a32 r ++ w32 amt

/-- An account with storage. -/
def withStorage (w : World) (a : Address) (nonce bal : Nat) (st : List (Nat × Nat)) (code : ByteArray) :
    World :=
  ⟨w.state.insert a ⟨nonce.toUInt64, bal.toU256, storageOf st, code⟩, w.transientStorage, w.storageWrites⟩

/-! ### The stand-in token's rule book: balances at the address's slot, allowances at `allowSlot` -/

def stTok : Token where
  addr := usdc
  addr_ne_zero := by decide +kernel
  reads := [usdc]
  balance w a := ((w.state.get usdc).storage.get a.toU256).toNat
  balance_lt _ _ := U256.toNat_lt _
  balance_local w w' h := by
    funext a
    rw [h usdc (List.mem_singleton_self _) a.toU256]

def stBook : RuleBook where
  token := stTok
  allowanceReads := [usdc]
  allowance w owner spender :=
    if owner = manager then ((w.state.get usdc).storage.get (allowSlot spender).toU256).toNat else 0
  allowance_local w w' h := by
    funext owner spender
    by_cases ho : owner = manager
    · rw [if_pos ho, if_pos ho, h usdc (List.mem_singleton_self _) (allowSlot spender).toU256]
    · rw [if_neg ho, if_neg ho]

/-! ### Countercase 6 -/

#eval show IO Unit from do
  IO.println "== countercase 6: a delegate-call fragment of a token payment (rule 2 on the stand-in)"
  let amt := 100
  let usdcSt : List (Nat × Nat) :=
    [(usdcImplSlot, standinImpl.toU256.toNat), (manager.toU256.toNat, 1000), (allowSlot payerP, 500)]
  let w := withAccount initWorld testEOA 0 (10 ^ 24) ByteArray.empty
  let w := withStorage w usdc 1 0 usdcSt proxyCode
  let w := withAccount w standinImpl 1 0 transferImplCode
  let w := withAccount w payerP 1 0 payerCode
  let w := withAccount w payerQ 1 0 payerCode
  let σ := w.state
  let data := payData recipientR amt
  let landing ← IO.ofExcept ((landingOf (histOf σ)).mapError IO.userError)
  let r ← IO.ofExcept ((runTx landing (withdrawalTx σ data payerP)).mapError IO.userError)
  let e := r.execution
  let cs := ownCall e :: callsTriedC [] (tried e.run)
  -- a CALL transfers value and a DELEGATECALL does not; `codeAddress` names the code that ran
  let payFound := cs.attach.filter fun ⟨c, _⟩ =>
    decide (c.made.call.message.target = some usdc) && c.made.call.message.transfersValue &&
      decide (sentBy c.made.call = payerP) && decide (c.made.call.message.context.calldata = data)
  let cFound := cs.attach.filter fun ⟨c, _⟩ =>
    decide (c.made.call.message.codeAddress = some standinImpl) && !c.made.call.message.transfersValue
  match payFound, cFound with
  | [⟨pay, hpay⟩], [⟨c, hc⟩] =>
    have _payTried : TriedInNext landing (withdrawalTx σ data payerP) r.admitted e pay :=
      ⟨r.admittedNext, r.isRun, by rw [← callsTriedC_eq]; exact hpay⟩
    have _cTried : TriedInNext landing (withdrawalTx σ data payerP) r.admitted e c :=
      ⟨r.admittedNext, r.isRun, by rw [← callsTriedC_eq]; exact hc⟩
    IO.println "  TriedInNext holds of the payment call and of the delegate call c (the membership proofs typecheck)"
    let payItem : Item := .call pay.made.call pay.made.inside pay.made.after
    check (decide (sentBy pay.made.call = payerP) && decide (pay.made.call.message.target = some usdc))
      "the payment call is P's call to usdc"
    check (decide (sentBy c.made.call = payerP) && decide (c.made.call.message.codeAddress = some standinImpl))
      "c runs standinImpl's code, sent with P as its sender (a delegate call keeps the caller)"
    check (noFrameInProgressB usdc pay) "TriedOutside usdc of the payment: NoFrameInProgress (noFrameInProgressB_iff)"
    check (!noFrameInProgressB usdc c) "TriedOutside usdc of c is false: the proxy's frame runs as usdc"
    check (rule2OnB stBook pay.made.call.start [payItem] pay.made.after)
      "rule 2 (FallsOnlyInUse) holds over the whole payment call (rule2OnB_iff)"
    check (!rule2OnB stBook c.made.call.start c.made.inside c.made.after)
      "rule 2 fails for c taken alone: its debit has no use recorded (rule2OnB_iff)"
    let post := stateWorld r.post
    check (stTok.balance post manager + amt == stTok.balance (stateWorld σ) manager &&
        stTok.balance post recipientR == amt)
      s!"the payment moved {amt}: manager {stTok.balance (stateWorld σ) manager} -> {stTok.balance post manager}, recipient 0 -> {stTok.balance post recipientR}"
    IO.println "  the old form (any call tried) is false on this run: c is tried and fails rule 2; the repaired TriedOutside excludes c"
  | pf, cf => throw (IO.userError s!"countercase 6: {pf.length} payment calls and {cf.length} delegate calls found")
  -- control: the same payment by payerQ, which the manager did not approve
  let data2 := payData recipientR amt
  let landing2 ← IO.ofExcept ((landingOf (histOf σ)).mapError IO.userError)
  let r2 ← IO.ofExcept ((runTx landing2 (withdrawalTx σ data2 payerQ)).mapError IO.userError)
  let cs2 := ownCall r2.execution :: callsTriedC [] (tried r2.execution.run)
  let payQ := cs2.filter fun c =>
    decide (c.made.call.message.target = some usdc) && c.made.call.message.transfersValue &&
      decide (sentBy c.made.call = payerQ)
  match payQ with
  | [pq] =>
    check (!rule2OnB stBook pq.made.call.start [.call pq.made.call pq.made.inside pq.made.after] pq.made.after)
      "control 6: rule 2 fails for the whole payment by an unapproved payer (rule2OnB_iff)"
  | l => throw (IO.userError s!"control 6: {l.length} payment calls found")
  IO.println "== countercase 6: done"

/-! ### Countercase 7 -/

/-- USDC at the proxy's address, with the admin `admin` in the admin slot, the implementation
`standinImpl` wired, not paused, supply `10^6`, and the manager holding `1000`. -/
def usdcWorld (admin : Address) : World :=
  let w := withAccount initWorld testEOA 3 (10 ^ 24) ByteArray.empty
  let w := withAccount w quietAdmin 3 0 ByteArray.empty
  let w := withAccount w standinImpl 1 0 transferImplCode
  let w := withAccount w evilImpl 1 0 markCode
  withStorage w usdc 1 0
    [(usdcImplSlot, standinImpl.toU256.toNat), (usdcAdminSlot, admin.toU256.toNat), (1, 0),
      (11, 10 ^ 6), (manager.toU256.toNat, 1000)] proxyCode

#eval show IO Unit from do
  IO.println "== countercase 7: the admin's upgradeToAndCall, which runs new code as USDC and puts the slot back"
  let σ := (usdcWorld testEOA).state
  let base := (histOf σ).now.state
  let landing ← IO.ofExcept ((landingOf (histOf σ)).mapError IO.userError)
  let upg := sel4 "upgradeToAndCall(address,bytes)" ++ a32 evilImpl ++ w32 0
  let r ← IO.ofExcept ((runTx landing (withdrawalTx σ upg usdc)).mapError IO.userError)
  let e := r.execution
  let cs := ownCall e :: callsTriedC [] (tried e.run)
  let outer := ownCall e
  let selfCalls := cs.filter fun c =>
    decide (c.made.call.message.target = some usdc) && c.made.call.message.transfersValue &&
      decide (sentBy c.made.call = usdc)
  let evCalls := cs.filter fun c =>
    decide (c.made.call.message.codeAddress = some evilImpl) && !c.made.call.message.transfersValue
  match selfCalls, evCalls with
  | [selfC], [evC] =>
    let post := stateWorld r.post
    IO.println s!"  admin's nonce: {(base.get testEOA).nonce.toNat} in the reading's state, {(outer.made.call.start.state.get testEOA).nonce.toNat} where the admin's call starts, {(selfC.made.call.start.state.get testEOA).nonce.toNat} where the self-call starts"
    check (keepsInOrderAtB standinImpl testEOA recipientR [allTried e])
      "old KeepsUsdcInOrder (wired to standinImpl, admin testEOA) holds over the transaction (keepsInOrderAtB_iff)"
    check (inOrderAtB standinImpl testEOA outer.made.call.start recipientR &&
        inOrderAtB standinImpl testEOA outer.made.after recipientR)
      "the two ends of the admin's call agree: in order where it starts and where it ends"
    check (!inOrderAtB standinImpl testEOA selfC.made.call.start recipientR)
      "the self-call starts with the new implementation installed, so it is not in order at its start"
    check (RunsAs usdc evC.made.call.message.context && succeeded evC.made.call.result)
      "the new code ran as USDC: a call with that code, its context recipient USDC, succeeded"
    check (sload usdc post 0x99 == 1) "the new code's write is kept (slot 0x99 = 1)"
    check (sload usdc post usdcImplSlot == standinImpl.toNat)
      "the implementation slot is put back before the transaction returns"
    check (!nonceSilentB testEOA selfC.made.call.start base)
      "repaired UsdcAdminSilent, nonce part: false, the admin's nonce changed (nonceSilentB_iff)"
    IO.println "  (the block part of UsdcAdminSilent, PlainAtBlockEnd and freshAt, is not checked: the history is empty)"
  | sc, ec => throw (IO.userError s!"countercase 7: {sc.length} self-calls and {ec.length} new-code calls found")
  -- control: the admin is a quiet account, and the transaction is an ordinary transfer
  IO.println "== control 7: the admin is quiet; an ordinary transfer runs through the proxy"
  let σq := (usdcWorld quietAdmin).state
  let baseQ := (histOf σq).now.state
  let landingQ ← IO.ofExcept ((landingOf (histOf σq)).mapError IO.userError)
  let rq ← IO.ofExcept ((runTx landingQ (withdrawalTx σq (payData recipientR 100) usdc)).mapError IO.userError)
  let oq := ownCall rq.execution
  check (nonceSilentB quietAdmin oq.made.call.start baseQ)
    "control 7: UsdcAdminSilent's nonce part holds: the quiet admin's nonce is unchanged (nonceSilentB_iff)"
  check (keepsInOrderAtB standinImpl quietAdmin recipientR [allTried rq.execution])
    "control 7: the old KeepsUsdcInOrder holds"
  check (stTok.balance (stateWorld rq.post) recipientR == 100 && stTok.balance (stateWorld rq.post) manager == 900)
    "control 7: the transfer was paid through the proxy: recipient 100, manager 900"
  IO.println "== countercases 6 and 7: every check and control as printed"

end Blanc.V4.Witness.TokenCountercase
