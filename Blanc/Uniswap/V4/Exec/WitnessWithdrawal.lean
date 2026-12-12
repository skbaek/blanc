import Blanc.Uniswap.V4.Exec.WitnessReview2Setup
import Blanc.Uniswap.V4.Exec.IntegrityCheckSpan

/-!
# The withdrawal statements' definitions, run on the deployed position manager (execute before proving)

Goal rule 4.1.14 for the definitions of `v4_withdraws_headline` (deleted on 2026-12-12; the
pays form `v4_withdrawal_pays_headline` concludes its `Withdrawn`, and its conduct premise
`OwnersSideQuietThroughout` is not evaluated here) and `v4_withdraws_in_call_headline` (`Headline/WithdrawalCall.lean`). Jaune runs the deployed position
manager (`Posm.code` at `Posm.addr`) against the deployed manager in a constructed world
(`Exec/WitnessAdditions.lean`'s `withPosm`, the harness's token and router), and this module
evaluates the statements' definitions on what ran, through the checks of
`Exec/WithdrawalCheck.lean`, each proved to decide or to imply the definition it checks.

**The transactions are run as the statement reads them.** Each withdrawal is a type-2 transaction
signed by the owner (`testEOA`, the throwaway test key of `Exec/WitnessHistory.lean`) carrying
`requestFor` with `noDeadline`, the next transaction of a `BlockInProgress` on the empty history at
the world reached so far (BPO2, chain 1; the pre-execution system calls run). The block admits it
(`AdmittedNext`, by evaluation), `Transaction.run` runs it (`Ran`, by evaluation), and
`isRun_of_ran` gives `IsRunAs` for the same execution, so the statement's execution is the one run.
Evaluated on it: `SendsAs` but its gas part, `HeldAs` where the block starts, the conduct premise
`KeptAsReadThroughout` for the world where the block starts as the reading, over the two stretches
of its span that exist here (the block so far, and inside the attempt: `KeptBy` and
`NoPermitAccepted`, by `keptBy_of_check`, `noPermit_of_check` and `keptAsReadInside_of_check`),
`NoCallFromZero` on the block so far and on `attempt`, `MinimaMet`, `BelowLimit`, and the outcome
`WithdrawnIn` on `executionDid` (so, with `Ran`, `Withdrawn`), each of its six parts printed, and
the call statement's reading of the same call (`ownCall`, `Asks` but its gas part, `ReadyAt`,
`PlainAt`, `KeptAsReadInside` where the call starts by `keptAsReadInside_of_check`, `MinimaMet`,
the zero-address part of `CallCertain`, `WithdrawnIn` on `CallMade.kept`). The recipient's balances, read from the
world after the transaction, are compared with `Lp.owed` where the removal starts.

The runs, in order, on one pool (ether and the harness token, fee 3000, no hook) whose price sits
inside tick 300:

* W1, W2, W3: an unsubscribed position (`[-600, 1200)`, `10^18`), after swaps both ways: amount 0
  (fee collection), a partial amount, then the rest (full);
* W4: a position with a subscriber that accepts everything (one `STOP`), by the bundled request
  `multicall[unsubscribe, removal]`, partial;
* W5: a position whose subscriber burns all gas on `notifyUnsubscribe`, bundled, full: the
  failure is ignored;
* W6, W7: positions above and below the price (`[1200, 2400)`, `[-2400, -1200)`): something is
  owed on one side only, ether for W6 and the token for W7;
* C1: the call statement for a call made by a contract: the position is owned by a relay (the
  harness's scriptable hook code, in its replay mode), and the owner's transaction asks it to call
  the position manager with `requestFor` and the block's own timestamp as the deadline. The call
  is found in `callsTried` of the transaction (`TriedInNext`), and the definitions are evaluated
  on it; its control, the deadline one second earlier, fails `NotPast` and the call reverts;
* S: a stranger's `multicall[permit, transferFrom]` with a permit the owner signed: the stranger
  takes the position. The conduct premise is false on that run, by its signature part only:
  `NoPermitAccepted` fails at the inner delegate-call frame `permit`, the one call that breaks it
  (`not_noPermit_of_check`), while `KeptBy` holds, since the stranger may not act on the position
  at the reading. The owner's withdrawal after it fails, and `ReadyAt` and `WithdrawnIn` are
  false of it.

Evaluated also, on every run and on C1: the position manager's half of `CertainInside`'s
`WithdrawalSlotsApart` and its `CallersApartInside`, over the call's hash list (`posmSlotsApartB`,
`callersApartInsideB`); the manager's half is not checked (its words are listed through a
`Finset`).

Controls, each run every build: on W2, `WithdrawnIn` with the amount one higher, with another
recipient, and with another position is false (by `withdrawnInB_iff`), at the named parts; `SendsAs`
and `Asks` refuse the request for the wrong amount; C1's late deadline; S; and the conduct check of the call statement bites: with the stranger's run
put inside a call to outside code, `keptAsReadInsideB` is false, and with that inside empty, true.

Not evaluated: the statements' history premises (`UnderManagerForks`, `ReadAtBlockEnds`,
`ContractsInPlace`, `PlainRecipient`, `SlotsApartAsRead`, the manager's half of
`WithdrawalSlotsApart`), since the contracts are placed in a constructed world and the history is
empty (the position manager's halves above read that empty history); the gas parts of `SendsAs`
and `Asks`, which read the gas figure the statements take as a parameter (the gas each
transaction used is printed); `CurrenciesBehave` but `BelowLimit` (the token rules and
`TokenPaysOut`/`EtherPaysOut`).
-/

namespace Blanc.V4.Witness.Withdrawal

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline
open Blanc.V4.Witness.Additions (liquidityCallsC ownCallsC)

/-! ### Accounts -/

/-- Another account, for the wrong-recipient control. -/
def otherR : Address := Nat.toAddress 0xc0ffee01
/-- A stranger. -/
def stranger : Address := Nat.toAddress 0x5f7a9e00
/-- The relay that owns the position C1 withdraws: the harness's hook code, replaying its input. -/
def relay : Address := Nat.toAddress 0x7e1a7000
/-- A subscriber that accepts every notification. -/
def subOk : Address := Nat.toAddress 0x5ab00001
/-- A subscriber that burns all its gas on `notifyUnsubscribe`. -/
def subBurn : Address := Nat.toAddress 0x5ab00002

def selNotifyUnsubscribe : Nat := selector "notifyUnsubscribe(uint256)"

/-- `STOP`. -/
def subOkCode : ByteArray := ⟨#[0x00]⟩

/-- `PUSH0 CALLDATALOAD PUSH1 0xe0 SHR PUSH4 sel EQ PUSH1 0x0f JUMPI STOP JUMPDEST PUSH1 0x0f
JUMP`: stops, except on `notifyUnsubscribe`, where it loops until its gas runs out. -/
def subBurnCode : ByteArray :=
  ⟨(([0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x63] ++ ((wordOf selNotifyUnsubscribe).drop 28) ++
    [0x14, 0x60, 0x0f, 0x57, 0x00, 0x5b, 0x60, 0x0f, 0x56]) : List UInt8).toArray⟩

def partsLine (parts : List (String × Bool)) : String :=
  ", ".intercalate (parts.map fun (n, b) => s!"{n.take 1}:{if b then "ok" else "NO"}")

def failingParts (held : Holding) (ask : Ask) (result : Except Fault Frame.Result) (kept : Item) :
    List String :=
  match withdrawnParts books held ask result kept with
  | some (_, parts) => (parts.filter fun (x : String × Bool) => !x.2).map Prod.fst
  | none => ["1 or 2: no success, or not exactly one removal"]

def describePayments (kept : Item) : String :=
  ", ".intercalate ((paymentsInC kept).map fun c =>
    if c.call.message.context.recipient = token then
      s!"token.transfer {Bytes.toHex (c.call.message.context.calldata.drop 4 |>.take 64)}"
    else s!"ether {c.call.message.context.value.toNat} wei to {c.call.message.context.recipient.toU256.toNat}")

/-- The world where the removal starts (the manager's `modifyLiquidity` call), if there is one. -/
def removalStart (kept : Item) : Option World :=
  match liquidityCallsC kept with
  | [removal] => some removal.call.start
  | _ => none

/-! ### A withdrawal sent as a transaction -/

/-- Run the owner's withdrawal of `held` with `ask` from `σ`, evaluate every definition named in
the module's docstring, and run the controls when `controls`. Returns the state after it. -/
def evalTx (name : String) (σ : State) (held : Holding) (ask : Ask) (controls := false)
    (subscriber : Option (Address × Bool) := none) : IO State := do
  IO.println s!"== {name}: position {held.t.toNat}, liquidity {held.liquidity}, amount {ask.amount}, subscribed {held.subscribed}"
  let w := stateWorld σ
  check (heldAsB w held) "HeldAs where the block starts (the reading)"
  let tx := withdrawalTx σ (requestFor held ask.amount ask.recipient noDeadline)
  let landing ← IO.ofExcept ((landingOf (histOf σ)).mapError IO.userError)
  let r ← IO.ofExcept ((runTx landing tx).mapError IO.userError)
  IO.println s!"  transaction gas used {r.gasUsed}; AdmittedNext, Ran, IsRunAs hold by evaluation"
  check (sendsB tx r.admitted held ask) "SendsAs (but its gas part)"
  let c := ownCall r.execution
  let att := attemptC c.made
  check (asksB held ask payDepth c.made.call) "Asks (but its gas part), at payDepth"
  check (readyAtB c held (sentBy c.made.call)) "ReadyAt where the call starts (the sender owns the position)"
  check (plainAtB c.made.call.start ask.recipient) "PlainAt the recipient where the call starts"
  -- the transaction statement's conduct, `KeptAsReadThroughout`, with `w` as the reading: the
  -- stretches of its span that exist here (no block after the reading's; the block so far; inside
  -- the attempt)
  let soFar := didSoFar landing
  check (Blanc.V4.Witness.Integrity.keptByB w held.t soFar &&
      Blanc.V4.Witness.Integrity.nestedClauseB w held.t soFar &&
      Blanc.V4.Witness.Integrity.noPermitB (Lp.owner w held.t) held.t soFar)
    "KeptAsReadThroughout, the block so far: KeptBy and NoPermitAccepted (keptBy_of_check, noPermit_of_check)"
  check (Blanc.V4.Witness.IntegritySpan.keptAsReadInsideB w held.t att)
    "KeptAsReadThroughout, inside the attempt: KeptBy and NoPermitAccepted (keptAsReadInside_of_check)"
  check (noCallFromZeroB soFar && noCallFromZeroB [att]) "NoCallFromZeroThroughout (block so far, attempt)"
  check (minimaMetB held ask att) "MinimaMet on attempt"
  -- the call statement's premises on the same call, read where the call starts
  check (Blanc.V4.Witness.IntegritySpan.keptAsReadInsideB c.made.call.start held.t att)
    "KeptAsReadInside where the call starts (the call statement; keptAsReadInside_of_check)"
  check (noCallFromZeroB [att]) "CertainInside part 1, NoCallFromZero on attempt (the call statement)"
  let hashed := soFar ++ c.before ++ [att]
  check (Blanc.V4.Witness.IntegritySpan.posmSlotsApartB (histOf σ) c.made.call.start held.t (sentBy c.made.call) hashed)
    "CertainInside part 2, the position manager's half, over the call's hash list (posmSlotsApart_of_check)"
  check (Blanc.V4.Witness.IntegritySpan.callersApartInsideB (histOf σ) c.made.call.start held.t hashed att)
    "CertainInside part 3, CallersApartInside (callersApartInside_of_check)"
  check (belowLimitB tokenBook att) "BelowLimit for the token"
  -- the subscriber is told of its removal, and its answer does not matter
  match subscriber with
  | none => pure ()
  | some (sub, answers) =>
    let told := (callsAmong (ownCallsC [att])).filter fun c =>
      c.call.message.context.recipient == sub &&
        calldataSelector c.call.message.context.calldata == selNotifyUnsubscribe
    check (told.length == 1 && told.all fun c => succeeded c.call.result == answers)
      s!"the subscriber is told once (notifyUnsubscribe, {told.map fun c => c.call.message.gas} gas), and {if answers then "succeeds" else "fails"}"
  let kept := executionDid r.execution
  let result := r.execution.settled
  match withdrawnParts books held ask result kept with
  | none => throw (IO.userError "WithdrawnIn: no success, or not exactly one removal")
  | some (removal, parts) =>
    let w0 := removal.call.start
    IO.println s!"  parts {partsLine parts}"
    IO.println s!"  payments: {describePayments kept}"
    IO.println s!"  owed where the removal starts: ether {Lp.owed w0 held.t ask.amount 0} (fees {Lp.feesOwed w0 held.t 0}), token {Lp.owed w0 held.t ask.amount 1} (fees {Lp.feesOwed w0 held.t 1}); sides {(Lp.owedSides w0 held.t ask.amount).map (repr · |>.pretty)}"
    IO.println s!"  FeesCountAfresh {feesCountAfreshB removal held.t}; liquidity {Lp.liquidity w0 held.t} -> {Lp.liquidity (settledWorld r.execution) held.t}"
    for (n, b) in parts do check b s!"WithdrawnIn part {n}"
  check (withdrawnInB books held ask result kept) "WithdrawnIn on executionDid; with Ran, Withdrawn"
  check (withdrawnInB books held ask c.made.call.result (keptC c.made)) "WithdrawnIn on CallMade.kept (the call statement's reading)"
  -- the recipient's balances, read from the world, against the specification
  match removalStart kept with
  | none => throw (IO.userError "no removal")
  | some w0 =>
    let post := stateWorld r.post
    let gotEther := etherOf post ask.recipient - etherOf w ask.recipient
    let gotToken := tokenOf post ask.recipient - tokenOf w ask.recipient
    check (gotEther == Lp.owed w0 held.t ask.amount 0 && gotToken == Lp.owed w0 held.t ask.amount 1)
      s!"the recipient received ({gotEther}, {gotToken}) = Lp.owed where the removal starts"
  if controls then
    let other := holdingAt w ((held.t.toNat + 1).toU256)
    for (what, held', ask') in [("the amount one higher", held, { ask with amount := ask.amount + 1 }),
        ("another recipient", held, { ask with recipient := otherR }),
        ("another position", { held with t := other.t }, ask)] do
      let failing := failingParts held' ask' result kept
      check (!withdrawnInB books held' ask' result kept)
        s!"control: WithdrawnIn is false with {what} (withdrawnInB_iff); failing parts {failing}"
    check (!sendsB tx r.admitted held { ask with amount := ask.amount + 1 }) "control: SendsAs refused with the amount one higher"
    check (!asksB held { ask with amount := ask.amount + 1 } payDepth c.made.call)
      "control: Asks refused with the amount one higher"
    -- the named parts that must fail
    check ((failingParts held { ask with amount := ask.amount + 1 } result kept).any (·.startsWith "5"))
      "control: the amount one higher fails part 5"
    check ((failingParts held { ask with recipient := otherR } result kept).any (·.startsWith "3"))
      "control: another recipient fails part 3"
    check ((failingParts { held with t := other.t } ask result kept).any (·.startsWith "5"))
      "control: another position fails part 5"
  pure r.post

/-- **A failing `noPermitB` refutes `NoPermitAccepted`**: the check decides it. -/
theorem not_noPermit_of_check {owner : Address} {t : U256} {items : List Item}
    (h : Blanc.V4.Witness.Integrity.noPermitB owner t items = false) : ¬ NoPermitAccepted owner t items := by
  intro hno
  rw [← Bool.not_eq_true] at h
  apply h
  unfold Blanc.V4.Witness.Integrity.noPermitB
  rw [List.all_eq_true]
  intro x hx
  cases x with
  | step _ => rfl
  | call made inside after =>
    show (!Blanc.V4.Witness.Integrity.permitAcceptedB owner t made) = true
    have hnot := hno made inside after hx
    cases hb : Blanc.V4.Witness.Integrity.permitAcceptedB owner t made
    · rfl
    · exact absurd ((Blanc.V4.Witness.Integrity.permitAcceptedB_iff owner t made).mp hb) hnot

/-! ### Setting up -/

def subscribeData (t : Nat) (sub : Address) : Bytes :=
  sel4 "subscribe(uint256,address,bytes)" ++ w32 t ++ a32 sub ++ w32 0x60 ++ w32 0

def callFrom (w : World) (caller dst : Address) (data : Bytes) : IO World := do
  let r ← IO.ofExcept ((Additions.ran? w caller dst 0 data).mapError IO.userError)
  pure (nextTx r.after)

/-! ### The stranger's permit -/

def permitTypehash : Nat := keccakN (asciiBytes "Permit(address spender,uint256 tokenId,uint256 nonce,uint256 deadline)")

def permitData (domain : Nat) (spender : Address) (t nonce deadline : Nat) : Bytes :=
  let structHash := keccakN (wordOf permitTypehash ++ addrWord spender ++ wordOf t ++ wordOf nonce ++ wordOf deadline)
  let digest := keccakN ([0x19, 0x01] ++ wordOf domain ++ wordOf structHash)
  let (r, s, par) := sign testKey digest
  let sig := wordOf r ++ wordOf s ++ [(27 + par).toUInt8]
  sel4 "permit(address,uint256,uint256,uint256,bytes)" ++ a32 spender ++ w32 t ++ w32 deadline ++
    w32 nonce ++ w32 0xa0 ++ w32 sig.length ++ pad32 sig

def transferFromData (src dst : Address) (t : Nat) : Bytes :=
  sel4 "transferFrom(address,address,uint256)" ++ a32 src ++ a32 dst ++ w32 t

#guard permitTypehash = 0x49ecf333e5b8c95c40fdafc95c1ad136e8914a8fb55e9dc8bb01eaa83a2df9ad

/-! ### The runs -/

#eval show IO Unit from do
  let w := Additions.withPosm initWorld
  let w := withAccount w testEOA 0 (10 ^ 24) ByteArray.empty
  let w := withAccount w recipientR 1 0 ByteArray.empty
  let w := withAccount w otherR 1 0 ByteArray.empty
  let w := withAccount w stranger 1 (10 ^ 18) ByteArray.empty
  let w := withAccount w relay 1 0 hookCode
  let w := withAccount w subOk 1 0 subOkCode
  let w := withAccount w subBurn 1 0 subBurnCode
  let w ← Additions.sessionOn w [mgr (callInitialize Additions.keyA Additions.sqrt0)]
  -- positions 1 to 7
  let w ← mintTo w (tickIx (-600)) (tickIx 1200) testEOA    -- 1: W1-W3
  let w ← mintTo w (tickIx (-600)) (tickIx 1200) testEOA    -- 2: W4, subscriber subOk
  let w ← mintTo w (tickIx 1200) (tickIx 2400) testEOA      -- 3: W6, above the price
  let w ← mintTo w (tickIx (-2400)) (tickIx (-1200)) testEOA -- 4: W7, below the price
  let w ← mintTo w (tickIx (-600)) (tickIx 1200) relay      -- 5: C1, held by the relay
  let w ← mintTo w (tickIx (-600)) (tickIx 1200) testEOA    -- 6: W5, subscriber subBurn
  let w ← mintTo w (tickIx (-600)) (tickIx 1200) testEOA    -- 7: S
  check (nextPositionNumber w == (8 : Nat).toU256) "seven positions minted"
  let w ← callFrom w testEOA Posm.addr (subscribeData 2 subOk)
  let w ← callFrom w testEOA Posm.addr (subscribeData 6 subBurn)
  check (Lp.hasSubscriber w 2 && Lp.hasSubscriber w 6 && Lp.subscriber w 2 == subOk) "positions 2 and 6 subscribed"
  -- fees, on both sides
  let w ← swapOn w true
  let w ← swapOn w false
  let σ := w.state
  let ask (x : Nat) (r : Address := recipientR) : Ask := Ask.canonical x r ⟨0, 0⟩
  let h1 := holdingAt (stateWorld σ) 1
  check (h1.owner == testEOA && h1.pool == Additions.keyA && h1.liquidity == L && !h1.subscribed)
    "position 1 read: owner, pool, 10^18, no subscriber"
  let σ ← evalTx "W1: amount 0 (fee collection)" σ h1 (ask 0)
  let h1 := holdingAt (stateWorld σ) 1
  let σ ← evalTx "W2: partial (4 * 10^17)" σ h1 (ask (4 * 10 ^ 17)) (controls := true)
  let h1 := holdingAt (stateWorld σ) 1
  check (h1.liquidity == 6 * 10 ^ 17) "position 1 then holds 6 * 10^17"
  let σ ← evalTx "W3: full" σ h1 (ask h1.liquidity)
  check (Lp.liquidity (stateWorld σ) 1 == 0) "position 1 then holds nothing"
  let h2 := holdingAt (stateWorld σ) 2
  check h2.subscribed "position 2 read with a subscriber"
  let σ ← evalTx "W4: subscribed (accepting), bundled, partial" σ h2 (ask (L / 3))
    (subscriber := some (subOk, true))
  check (!Lp.hasSubscriber (stateWorld σ) 2 && Lp.subscriber (stateWorld σ) 2 == 0) "position 2 then has no subscriber"
  let h6 := holdingAt (stateWorld σ) 6
  check h6.subscribed "position 6 read with a subscriber"
  let σ ← evalTx "W5: subscribed (burns its gas on notifyUnsubscribe), bundled, full" σ h6 (ask L)
    (subscriber := some (subBurn, false))
  let h3 := holdingAt (stateWorld σ) 3
  let σ ← evalTx "W6: above the price, full: ether only" σ h3 (ask L)
  let h4 := holdingAt (stateWorld σ) 4
  let σ ← evalTx "W7: below the price, partial: the token only" σ h4 (ask (L / 2))
  -- C1: a call made by a contract (the call statement)
  let h5 := holdingAt (stateWorld σ) 5
  check (h5.owner == relay) "position 5 is held by the relay"
  let ts := txBlock.timestamp.toNat
  let mut σc := σ
  for (late, deadline) in [(true, ts - 1), (false, ts)] do
    let a5 : Ask := { ask (L / 4) with deadline }
    let req := requestOf h5 a5
    IO.println s!"== C1{if late then " (control: deadline one second before the block)" else ""}: the relay calls the position manager, deadline {deadline}"
    let tx := withdrawalTx σc (script [{ target := Posm.addr, data := req }] false) relay
    let landing ← IO.ofExcept ((landingOf (histOf σc)).mapError IO.userError)
    let r ← IO.ofExcept ((runTx landing tx).mapError IO.userError)
    let found := (ownCall r.execution :: callsTriedC [] (tried r.execution.run)).attach.filter fun c =>
      decide (c.1.made.call.message.context.calldata = req)
    check (found.length == 1) s!"one call tried in the transaction carries the request ({found.length})"
    match found with
    | [⟨c, hc⟩] =>
      -- `TriedInNext` holds: admitted, run, and the call is among those tried
      have _tried : TriedInNext landing tx r.admitted r.execution c :=
        ⟨r.admittedNext, r.isRun, by rw [← callsTriedC_eq]; exact hc⟩
      check (sentBy c.made.call == relay && c.before.length > 0) "TriedInNext: sent by the relay, inside the transaction"
      check (readyAtB c h5 (sentBy c.made.call)) "ReadyAt where the call starts (the relay owns the position; no manager frame in progress)"
      check (plainAtB c.made.call.start a5.recipient) "PlainAt the recipient"
      check (Blanc.V4.Witness.IntegritySpan.keptAsReadInsideB c.made.call.start h5.t (attemptC c.made) &&
          noCallFromZeroB [attemptC c.made])
        "KeptAsReadInside where the call starts, and CertainInside part 1 (NoCallFromZero), on attempt (keptAsReadInside_of_check)"
      let hashed := didSoFar landing ++ c.before ++ [attemptC c.made]
      check (Blanc.V4.Witness.IntegritySpan.posmSlotsApartB (histOf σc) c.made.call.start h5.t (sentBy c.made.call) hashed &&
          Blanc.V4.Witness.IntegritySpan.callersApartInsideB (histOf σc) c.made.call.start h5.t hashed (attemptC c.made))
        s!"CertainInside parts 2 (the position manager's half) and 3, over the call's hash list ({c.before.length} items before the call)"
      if late then
        check (!notPastB deadline c.made.call) "control: NotPast is false"
        check (!asksB h5 a5 1018 c.made.call) "control: Asks refused"
        check (!succeeded c.made.call.result) "control: the call reverted (the position manager's DeadlinePassed)"
        check (!withdrawnInB books h5 a5 c.made.call.result (keptC c.made)) "control: WithdrawnIn is false"
      else
        check (asksB h5 a5 1018 c.made.call) "Asks (but its gas part), deadline the block's timestamp, depth 1018"
        check (minimaMetB h5 a5 (attemptC c.made)) "MinimaMet on attempt"
        IO.println s!"  parts {partsLine ((withdrawnParts books h5 a5 c.made.call.result (keptC c.made)).map (·.2) |>.getD [])}; payments: {describePayments (keptC c.made)}"
        check (withdrawnInB books h5 a5 c.made.call.result (keptC c.made)) "WithdrawnIn on CallMade.kept"
        let w0 := (removalStart (keptC c.made)).getD (stateWorld σc)
        let post := stateWorld r.post
        check (etherOf post a5.recipient - etherOf (stateWorld σc) a5.recipient == Lp.owed w0 h5.t a5.amount 0 &&
            tokenOf post a5.recipient - tokenOf (stateWorld σc) a5.recipient == Lp.owed w0 h5.t a5.amount 1)
          "the recipient received Lp.owed where the removal starts"
    | _ => pure ()
    σc := r.post
  -- S: the stranger takes position 7 with the owner's permit
  IO.println "== S: a stranger's multicall[permit, transferFrom], the permit signed by the owner"
  let w := stateWorld σc
  let domain ← match runCall w stranger Posm.addr 0 (sel4 "DOMAIN_SEPARATOR()") with
    | .success out .. => pure (wordAt out 0)
    | _ => throw (IO.userError "DOMAIN_SEPARATOR failed")
  let h7 := holdingAt w 7
  check (h7.owner == testEOA) "position 7 is the owner's"
  let data := bundle (permitData domain stranger 7 0 (ts + 3600)) (transferFromData testEOA stranger 7)
  let s ← IO.ofExcept ((Additions.ran? w stranger Posm.addr 0 data).mapError IO.userError)
  let item := Item.call s.made s.inside s.after
  check (Lp.owner s.after 7 == stranger) "the stranger now owns position 7"
  check (!approvedOrOwnerB s.made.start stranger 7) "where the stranger's call starts, it may not act on position 7"
  -- the conduct premise (`KeptAsReadThroughout`'s two parts), with `w` as the reading
  check (Blanc.V4.Witness.Integrity.keptByB w 7 [item] && Blanc.V4.Witness.Integrity.nestedClauseB w 7 [item])
    "KeptBy holds on the stranger's run: the stranger may not act on position 7 at the reading (keptBy_of_check)"
  check (!Blanc.V4.Witness.Integrity.noPermitB testEOA 7 [item])
    "NoPermitAccepted is false on the stranger's run (not_noPermit_of_check): the conduct premise fails"
  let accepting := (everywhere [item]).filterMap fun
    | .call made _ _ => if Blanc.V4.Witness.Integrity.permitAcceptedB testEOA 7 made then some made else none
    | .step _ => none
  check (accepting.length == 1) s!"exactly one call breaks it ({accepting.length})"
  match accepting with
  | [made] =>
    check (sentBy made == stranger && calldataSelector made.message.context.calldata == selector "permit(address,uint256,uint256,uint256,bytes)" &&
        made.message.target == some Posm.addr && made.caller.isSome && !made.message.transfersValue)
      "it is the inner delegate-call frame permit, sent by the stranger"
    check (Lp.approved made.start 7 != stranger) "where the permit frame starts, the stranger is not yet approved"
  | _ => pure ()
  -- control: the call statement's conduct check bites. The stranger's run, put inside a call to
  -- outside code (the relay) as what that code did, breaks `KeptAsReadInside` for the reading `w`;
  -- with that inside empty it holds.
  let outside : Call := { s.made with message := { s.made.message with
    context := { s.made.message.context with recipient := relay, code := hookCode } } }
  check (!Blanc.V4.Witness.IntegritySpan.keptAsReadInsideB w 7 (Item.call outside [item] s.after))
    "control: KeptAsReadInside is false with the stranger's run inside outside code inside the call"
  check (Blanc.V4.Witness.IntegritySpan.keptAsReadInsideB w 7 (Item.call outside [] s.after))
    "control: and true with that inside empty"
  -- the owner's withdrawal after it fails
  let σ := s.after.state
  let a7 := ask (L / 2)
  let tx := withdrawalTx σ (requestFor h7 a7.amount a7.recipient noDeadline)
  let landing ← IO.ofExcept ((landingOf (histOf σ)).mapError IO.userError)
  let r ← IO.ofExcept ((runTx landing tx).mapError IO.userError)
  let c := ownCall r.execution
  check (!heldAsB (stateWorld σ) h7) "S: HeldAs false at the reading taken before the stranger's run"
  check (!readyAtB c h7 testEOA) "S: ReadyAt false for the owner's withdrawal"
  check (!succeeded r.execution.settled) s!"S: the owner's withdrawal fails ({Additions.describe r.execution.settled})"
  check (!withdrawnInB books h7 a7 r.execution.settled (executionDid r.execution)) "S: WithdrawnIn is false"
  IO.println "== the withdrawal statements' definitions hold on every run, and every control bites"

end Blanc.V4.Witness.Withdrawal
