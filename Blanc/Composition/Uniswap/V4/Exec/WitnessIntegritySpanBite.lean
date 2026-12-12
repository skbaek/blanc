import Blanc.Composition.Uniswap.V4.Exec.IntegrityCheckSpan
import Blanc.Composition.Uniswap.V4.Exec.WitnessCountercase

/-!
# Integrity's companion, bitten inside an owner's withdrawal (countercase 8 of the second review)

Goal rule 4.1.14. The earlier companion run (`Exec/WitnessIntegritySpan.lean`) had a control inside
the withdrawal that did not fail: the manager reverted the stranger's transfer. Here a call that is
not reverted changes who may act on the position, inside the owner's withdrawal of a subscribed
position.

**The run.** Owner `testEOA` mints positions `1` and `2` on pool A and subscribes them. Two
subscribers, both operators of the owner (so they may act on the positions at the reading):

* `subStr` (position 1's subscriber): when told of its removal (`notifyUnsubscribe`) it calls
  `approve(stranger, t)` on the position manager, then makes one more call, to `probe`, an account
  with no code. The stranger is approved for `t` before `probe` is called.
* `subOk` (position 2's subscriber, the honest control): accepts and does nothing (`STOP`).

The owner's transaction sends `requestFor` (the subscribed position's request: unsubscribe, then
decrease) for each position, to the position manager, without a revert. The insides of the span are
`spanInsidesC` of the attempt: those of each call the attempt made to outside code (three lists on
each run, 85 items on the stranger run and 44 on the honest one, the position manager's own calls
among them). On the stranger run, the list of `subStr`'s call holds `approve(stranger, 1)`, which
succeeds, and then `probe`, whose start has the stranger approved.

**Checks** (`Exec/IntegrityCheckSpan.lean`, `Exec/IntegrityCheck.lean`), evaluated over every inside
of the span, each decided by a check proved equal to or sound for the definition it checks:

* `keptByB`: `KeptBy`'s first two parts, `KeptAtEnds` (the first draft's conclusion);
* `nestedClauseB`: `KeptBy`'s third part, the repair (b) clause about calls nested in a member's call;
* `nobodyNewFreeB`: `NobodyNewFree`, the premise-free form of `NobodyNewIn` (the companion's part 3);
* `leftTheSameB`: `LeftTheSame` (the companion's part 4).

Expected, and printed: on the honest run every check holds. On the stranger run `keptByB` and
`nobodyNewFreeB` are false (the approval and the call that follows it), `leftTheSameB` holds (the
approval is not part of `SamePosition`), and `nestedClauseB` holds vacuously (no member's call nests
a call in this span). So the repaired `KeptBy` is false through its second part, not its third, in
a history that keeps the stranger's operator word apart (since 2026-12-11 `KeptBy`'s parts 2 and 3
speak only of such accounts; `keptByB` checks the first draft's form, about every account).

**Not checked.** `NobodyNewIn` itself needs `PosmSlotsApart` for the stranger, a premise about the
hashed storage that the constructed world does not supply (its history is empty); the premise-free
`NobodyNewFree` is what is evaluated, and it is stronger, so its failure is what the run shows. The
landing part of `ClosedAndSameThroughout` (`SamePosition` at the landing) is the reading itself, and
the block part (`blockDid`, `didSoFar`) is empty.

Every check is run at build time: a check that fails stops the module.
-/

namespace Blanc.V4.Witness.SpanBite

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline
  Blanc.V4.Witness.Withdrawal Blanc.V4.Witness.Integrity Blanc.V4.Witness.IntegritySpan
open Blanc.V4.Witness.Countercase (operatorData posmBytes)

/-! ### Accounts and code -/

/-- The subscriber of position 1: approves `stranger` for the position it is told of, then calls
`probe`. -/
def subStr : Address := Nat.toAddress 0x5ab00004
/-- An account with no code, called after the approval. -/
def probe : Address := Nat.toAddress 0x9e0be00

/-- `PUSH0 CALLDATALOAD PUSH1 e0 SHR PUSH4 notifyUnsubscribe EQ PUSH1 0f JUMPI STOP JUMPDEST`, then
`PUSH4 approve PUSH1 e0 SHL PUSH0 MSTORE`, `PUSH20 stranger PUSH1 04 MSTORE` (the spender),
`PUSH1 04 CALLDATALOAD PUSH1 24 MSTORE` (the position), `PUSH0 PUSH0 PUSH1 44 PUSH0 PUSH0 PUSH20 posm
GAS CALL POP` (the approval), then `PUSH0 PUSH0 PUSH0 PUSH0 PUSH0 PUSH20 probe GAS CALL POP STOP`. -/
def subStrangerCode : ByteArray :=
  ⟨(([0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x63] ++ ((wordOf selNotifyUnsubscribe).drop 28) ++
    [0x14, 0x60, 0x0f, 0x57, 0x00, 0x5b, 0x63] ++ ((wordOf selApprove).drop 28) ++
    [0x60, 0xe0, 0x1b, 0x5f, 0x52, 0x73] ++ (addrWord stranger).drop 12 ++ [0x60, 0x04, 0x52,
      0x60, 0x04, 0x35, 0x60, 0x24, 0x52, 0x5f, 0x5f, 0x60, 0x44, 0x5f, 0x5f, 0x73] ++ posmBytes ++
    [0x5a, 0xf1, 0x50, 0x5f, 0x5f, 0x5f, 0x5f, 0x5f, 0x73] ++ (addrWord probe).drop 12 ++
    [0x5a, 0xf1, 0x50, 0x00]) : List UInt8).toArray⟩

#guard subStrangerCode.data[0x0f]! = 0x5b
#guard selApprove = 0x095ea7b3

/-! ### The runs -/

/-- The owner's transaction withdrawing `amount` of position `t` from `σ`: the attempt (the call the
transaction makes to the position manager), and the run. -/
def spanRun (σ : State) (t : U256) (amount : Nat) :
    IO (CallTried × TopLevel.Execution × State) := do
  let held := holdingAt σ t
  let landing ← IO.ofExcept ((landingOf (histOf σ)).mapError IO.userError)
  let tx := withdrawalTx σ (requestFor held amount recipientR noDeadline)
  let r ← IO.ofExcept ((runTx landing tx).mapError IO.userError)
  pure (ownCall r.execution, r.execution, r.post)

/-- The span's checks of one run: the insides of the attempt, and the verdict of each check. -/
def spanChecks (name : String) (read : World) (c : CallTried) (t : U256) (expectStranger : Bool) : IO Unit := do
  IO.println s!"== {name}"
  let att := attemptC c.made
  let insides := spanInsidesC att
  let items := insides.flatten
  IO.println s!"  the attempt's span has {insides.length} inside list(s) with {items.length} item(s) in all"
  check (succeeded c.made.call.result) "the owner's withdrawal succeeds (the decrease is the owner's)"
  let keptAtEnds := insides.all (keptByB read t)
  let nested := insides.all (nestedClauseB read t)
  let nobodyNew := insides.all (nobodyNewFreeB read t)
  let same := insides.all (leftTheSameB t)
  let violations := insides.flatMap (nestedViolationB read t)
  IO.println s!"  KeptAtEnds (parts 1 and 2, keptByB) on the span: {keptAtEnds}"
  IO.println s!"  nested clause (part 3, nestedClauseB) on the span: {nested}; nested violations: {violations.length}"
  IO.println s!"  NobodyNewFree (nobodyNewFreeB) on the span: {nobodyNew}"
  IO.println s!"  LeftTheSame (leftTheSameB) on the span: {same}"
  if expectStranger then
    check (!keptAtEnds) "repaired KeptBy is false through its parts 1 and 2 (keptByB, the approval's after-state)"
    check (nested) "KeptBy's nested clause holds on this span: no member's call nests a call here (a vacuous part 3)"
    check (!nobodyNew) "NobodyNewFree is false: a call inside the span starts with the stranger approved (nobodyNewFreeB)"
    check (same) "LeftTheSame holds: the approval is not part of SamePosition (leftTheSameB)"
  else
    check keptAtEnds "honest: KeptBy's parts 1 and 2 hold on the span (keptByB)"
    check nested "honest: the nested clause holds (nestedClauseB)"
    check nobodyNew "honest: NobodyNewFree holds on the span (nobodyNewFreeB)"
    check same "honest: LeftTheSame holds on the span (leftTheSameB)"
    check (violations.isEmpty) "honest: no nested violation"

#eval show IO Unit from do
  let w := Blanc.V4.Witness.Additions.withPosm initWorld
  let w := withAccount w testEOA 0 (10 ^ 24) ByteArray.empty
  let w := withAccount w recipientR 1 0 ByteArray.empty
  let w := withAccount w subOk 1 0 subOkCode
  let w := withAccount w subStr 1 0 subStrangerCode
  let w ← Blanc.V4.Witness.Additions.sessionOn w
    [mgr (callInitialize Blanc.V4.Witness.Additions.keyA Blanc.V4.Witness.Additions.sqrt0)]
  let w ← mintTo w (tickIx (-600)) (tickIx 1200) testEOA  -- 1: subscribed to subStr
  let w ← mintTo w (tickIx (-600)) (tickIx 1200) testEOA  -- 2: subscribed to subOk
  check (nextPositionNumber w == (3 : Nat).toU256) "two positions minted"
  let w ← callFrom w testEOA Posm.addr (operatorData subStr)
  let w ← callFrom w testEOA Posm.addr (operatorData subOk)
  let w ← callFrom w testEOA Posm.addr (subscribeData 1 subStr)
  let w ← callFrom w testEOA Posm.addr (subscribeData 2 subOk)
  check (Lp.subscriber w 1 == subStr && Lp.subscriber w 2 == subOk && Lp.hasSubscriber w 1 && Lp.hasSubscriber w 2)
    "positions 1 and 2 are subscribed to subStr and subOk"
  check (Integrity.approvedOrOwnerB w subStr 1 && Integrity.approvedOrOwnerB w subOk 2)
    "both subscribers are operators of the owner at the reading"
  check (Lp.approved w 1 == 0 && Lp.approved w 2 == 0) "nobody is approved for a position at the reading"
  let σ := w.state
  -- the stranger run: position 1, subscribed to subStr
  let (c1, _, post1) ← spanRun σ (1 : Nat).toU256 (L / 2)
  let read := stateWorld σ
  let t1 := (1 : Nat).toU256
  -- the approval and the call after it are in the span
  let spanItems := (spanInsidesC (attemptC c1.made)).flatten
  let approvals := (everywhere spanItems).filterMap fun
    | .call made _ _ =>
      if decide (sentBy made = subStr) && decide (made.message.context.recipient = Posm.addr) &&
          decide (calldataSelector made.message.context.calldata = selApprove) then some (succeeded made.result)
      else none
    | .step _ => none
  check (approvals == [true]) "the span holds subStr's approve call, and it succeeded"
  let probes := (everywhere spanItems).filter fun
    | .call made _ _ => decide (made.message.context.recipient = probe)
    | .step _ => false
  check (probes.length == 1) "the span holds the call to probe, after the approval"
  check (match probes with
      | [.call made _ _] => Integrity.approvedOrOwnerB made.start stranger t1 && !Integrity.approvedOrOwnerB read stranger t1
      | _ => false)
    "stranger is approved for position 1 where the probe call starts, and was not at the reading"
  spanChecks "countercase 8: subStr approves stranger inside the owner's withdrawal of position 1" read c1 t1 true
  check (Lp.approved (stateWorld post1) t1 == stranger) "the approval is kept in the transaction's world"
  -- the honest run: position 2, subscribed to subOk, which does nothing
  let (c2, _, _) ← spanRun σ (2 : Nat).toU256 (L / 2)
  spanChecks "control 8: subOk, quiet, inside the owner's withdrawal of position 2" read c2 (2 : Nat).toU256 false
  IO.println "== countercase 8: every check and control as printed"

end Blanc.V4.Witness.SpanBite
