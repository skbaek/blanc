import Blanc.Composition.Uniswap.V4.Exec.IntegrityCheckSpan
import Blanc.Composition.Uniswap.V4.Exec.WitnessIntegrity
import Blanc.Composition.Uniswap.V4.Exec.WitnessReview2Setup
import Blanc.Composition.Uniswap.V4.Exec.WitnessWithdrawal

/-!
# The companion's conclusion, the signature premise, and the conduct premise, run on the position manager

Goal rule 4.1.14 for `v4_position_kept_throughout` (`Headline/Integrity.lean`), for the one conduct premise
(`OwnersSideSendsNothing`, `Headline/Conduct.lean`), and for integrity's signature premise as narrowed on
2026-12-10 (`NoPermitAccepted`). Jaune runs the deployed position manager in the world of
`Exec/WitnessIntegrity.lean` (`mintedWorld`: Alice mints position `1` on pool A; `alice` is the harness
sender). The checks of `Exec/IntegrityCheckSpan.lean` are evaluated on the items each run gives; each
check is proved sound there (or equivalent to its definition).

**1. The companion's conclusion, over an owner's withdrawal.** Alice sends the withdrawal of half of
position `1` (`requestFor`, to a recipient `thief` that is paid ether by the position manager, so its code
runs inside the withdrawal, as outside code).

* Honest run: `thief` has code that does nothing (`STOP`). Nobody approved may act on `1`.
* Control: at the reading Alice has approved `thief` for `1`, and `thief`'s code, run inside the
  withdrawal, calls the position manager with `transferFrom(alice, thief, 1)`. That is a call by an
  account that may act on `1` where it starts, and it changes the owner: `LeftTheSame` is false on the
  span, and the withdrawal succeeds (the removal is done before the payment).

Evaluated per run: `NobodyNewFree` and `LeftTheSame` over each inside of the span (`spanInsidesC` of the
attempt, the computable `CallMade.attempt`), with the withdrawal's own call excluded as the statement
excludes it. Not evaluated: `ClosedAndSameThroughout`'s part 2 (the landing world's slots, which read the
history); here the landing world is the reading (the transaction starts there), so that part is trivially
true of the run, and the history premises are not built (no earlier block, `blockDid` and `didSoFar` are
empty).

**2. The one conduct premise (`OwnersSideSendsNothing`).** On the honest increase of position `2` by
Alice, the check for position `1` holds: the call is Alice's (the owner's side), its data names position
`2`, and the certificate of the request (its actions, none about `1`) shows the modify part is quiet. On
the control in which Alice approves `bob` for position `1`, the check is false, and
`not_ownersQuiet_of_approve` refutes the premise. Without the certificate the honest check is false: the
certificate is what the check uses, not an assumption.

**3. The signature premise.** Positions `1` and `2` are minted to `testEOA`, whose key signs. An honest
run: `stranger` sends a permit for position `2` that the position manager accepts (`bob` approved for
`2`). `NoPermitAccepted testEOA 1` stays true (`noPermitB`); `PermitAccepted` holds of that call for
`2`, which the narrowed premise does not count. Control: a permit for position `1` accepted, and the
check is false.

Every run and control is checked at build time: a check that fails stops the module.
-/

namespace Blanc.V4.Witness.IntegritySpanRuns

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline
  Blanc.V4.Witness.Additions Blanc.V4.Witness.Integrity Blanc.V4.Witness.IntegritySpan

/-! ### Helpers -/

/-- The thief's code, at its own address: on a call from the position manager (its caller), it asks the
position manager to transfer position `1` from `victim` to itself, and stops. Byte layout: `PUSH4
transferFrom; PUSH1 e0; SHL; PUSH0; MSTORE` (selector at memory 0); `PUSH20 victim; PUSH1 04; MSTORE`;
`PUSH20 taker; PUSH1 24; MSTORE`; `PUSH1 01; PUSH1 44; MSTORE`; `PUSH0 PUSH0 PUSH1 64 PUSH0 PUSH0 CALLER GAS
CALL` (to the caller, 100 bytes, no value); `STOP`. -/
def thiefBytes (victim taker : Address) : Bytes :=
  [0x63] ++ sel4 "transferFrom(address,address,uint256)" ++ [0x60, 0xe0, 0x1b, 0x5f, 0x52] ++
    [0x73] ++ (a32 victim).drop 12 ++ [0x60, 0x04, 0x52] ++
    [0x73] ++ (a32 taker).drop 12 ++ [0x60, 0x24, 0x52] ++
    [0x60, 0x01, 0x60, 0x44, 0x52] ++
    [0x5f, 0x5f, 0x60, 0x64, 0x5f, 0x5f, 0x33, 0x5a, 0xf1, 0x00]

def thiefCode (victim taker : Address) : ByteArray := ⟨(thiefBytes victim taker).toArray⟩

def stopCode : ByteArray := ⟨#[0x00]⟩

/-- `approve(address,uint256)`: `to` for position `t`. -/
def approveData (dst : Address) (t : Nat) : Bytes := sel4 "approve(address,uint256)" ++ a32 dst ++ w32 t

/-- A call from `caller` to the position manager with `data`, and the world after it, as the next
transaction's reading. -/
def callFromW (w : World) (caller : Address) (data : Bytes) : IO World := do
  let r ← IO.ofExcept ((ran? w caller Posm.addr 0 data).mapError IO.userError)
  pure (nextTx r.after)

/-- What the owner reads of position `t` at `w` (as `Exec/WitnessReview2Setup.lean`). -/
def holdingOf (w : World) (t : U256) : Holding :=
  ⟨t, Lp.owner w t, Lp.poolKey w t, Lp.liquidity w t, Lp.hasSubscriber w t⟩

def showList (xs : List Bool) : String := s!"{xs.length} lists, {(xs.filter id).length} pass"

/-- The span checks of the withdrawal: every inside of the attempt's span passes `NobodyNewFree` and
`LeftTheSame`. -/
def spanLists (read : World) (t : U256) (att : Item) : List Bool :=
  (spanInsidesC att).map fun L => nobodyNewFreeB read t L && leftTheSameB t L

/-! ### 1. The companion's conclusion over an owner's withdrawal -/

/-- A withdrawal of `amount` from `read` by `alice`, to `recipient`: the run and the attempt item. -/
def withdraw (read : World) (t : U256) (amount : Nat) (recipient : Address) :
    IO (Additions.Ran × Item) := do
  let r ← IO.ofExcept ((ran? read alice Posm.addr 0
    (requestFor (holdingOf read t) amount recipient noDeadline)).mapError IO.userError)
  pure (r, attemptItemC r.made r.inside r.after)

def scenarioWithdrawal : IO Unit := do
  let t : U256 := (1 : Nat).toU256
  let amount := 5 * 10 ^ 17
  let thief := Nat.toAddress 0x7e1f0
  IO.println "== 1. the companion's conclusion: alice's withdrawal of half of position 1"
  let w0 ← mintedWorld
  -- honest: the recipient's code does nothing
  let readH := withCode w0 thief stopCode
  check (Lp.owner readH t == alice) "honest: at the reading alice owns position 1"
  check (!approvedOrOwnerB readH thief t) "honest: at the reading the recipient may not act on 1"
  let (rH, attH) ← withdraw readH t amount thief
  let spanH := spanInsidesC attH
  IO.println s!"  honest span: {showList ((spanLists readH t attH))}; inside calls: {spanH.map List.length}"
  check (Lp.liquidity rH.after t < Lp.liquidity readH t) "honest: the withdrawal reduced position 1"
  check (Lp.owner rH.after t == alice) "honest: alice still owns position 1 after the withdrawal"
  check ((spanLists readH t attH).all id) "honest: NobodyNewFree and LeftTheSame hold on the span (ClosedAndSameThroughout parts 3 and 4)"
  -- control, as run: the recipient was approved at the reading, and its code tries the transfer inside
  -- the withdrawal. Posm refuses the transfer there (a revert), so the span is unchanged.
  let read1 ← callFromW w0 alice (approveData thief 1)
  check (approvedOrOwnerB read1 thief t) "control: at the reading the recipient is approved for 1"
  let readC := withCode read1 thief (thiefCode alice thief)
  let (rC, attC) ← withdraw readC t amount thief
  let spanC := spanInsidesC attC
  printTrace t readC (spanC.foldl (· ++ ·) [])
  for m in (callsOf (spanC.foldl (· ++ ·) [])).map (·.1) do
    IO.println s!"  the thief's inner call, as run: {Additions.describe m.result}"
  IO.println s!"  control span, as run: {showList (spanLists readC t attC)}"
  check (Lp.owner rC.after t == alice) "control, as run: the thief's transfer reverted; alice still owns 1"
  check ((spanLists readC t attC).all id) "control, as run: the span holds (the reverted call changed nothing)"
  -- bite: the same transfer, run outside the withdrawal (it succeeds there), placed in the span as the
  -- outside code's inside; the span's LeftTheSame refutes it
  let direct ← IO.ofExcept ((ran? read1 thief Posm.addr 0
    (sel4 "transferFrom(address,address,uint256)" ++ a32 alice ++ a32 thief ++ w32 1)).mapError IO.userError)
  let dItem : Item := .call direct.made direct.inside direct.after
  check (Lp.owner direct.after t == thief) "bite: run outside the withdrawal, the transfer makes the recipient the owner"
  check (approvedOrOwnerB direct.made.start thief t) "bite: the recipient may act on 1 where its transfer starts"
  check (nobodyNewFreeB read1 t [dItem]) "bite: NobodyNewFree holds of the transfer (it acts only as the reading allows)"
  check (!leftTheSameB t [dItem]) "bite: LeftTheSame is false on the transfer, as a span inside (leftTheSameB_iff)"

/-! ### 2. The one conduct premise, `OwnersSideSendsNothing` -/

def scenarioConduct : IO Unit := do
  let t : U256 := (1 : Nat).toU256
  let t2 : U256 := (2 : Nat).toU256
  IO.println "== 2. OwnersSideSendsNothing for position 1: honest increase of position 2; control: alice approves bob for 1"
  let w0 ← mintedWorld
  let mint2 : Addition := .mint keyA (tickIx (-600)) (tickIx 1200) 1
  let m ← runAdd w0 mint2 (askOf (10 ^ 18) (10 ^ 30) (10 ^ 30) []) paySettling
  let read := nextTx m.after
  let move : Addition := .increase 2
  let ask := askOf (5 * 10 ^ 17) (10 ^ 30) (10 ^ 30) []
  let r ← runAdd read move ask paySettling
  let items : List Item := [.call r.made r.inside r.after]
  let certs : List (Headline.Entry × List PosmAction) :=
    [(.unlocking Additions.deadline, paySettling.before ++ move.action ask :: paySettling.after)]
  check (Lp.owner read t == alice && Lp.owner read t2 == alice) "at the reading alice owns positions 1 and 2"
  check (ownersQuietB read t certs items) "honest: OwnersSideSendsNothing for 1 holds (ownersQuiet_of_check)"
  check (!ownersQuietB read t [] items) "honest, without the certificate: the check is false (its modify part is unknown)"
  -- control: alice approves bob for position 1
  let ra ← IO.ofExcept ((ran? read alice Posm.addr 0 (approveData bob 1)).mapError IO.userError)
  let itemsA : List Item := [.call ra.made ra.inside ra.after]
  check (approvedOrOwnerB read alice t && succeeded ra.made.result &&
      calldataSelector ra.made.message.context.calldata == selApprove &&
      calldataWord ra.made.message.context.calldata 1 == t.toNat)
    "control: the call is alice's approve of position 1 (not_ownersQuiet_of_approve's hypotheses)"
  check (!ownersQuietB read t [] itemsA) "control: OwnersSideSendsNothing for 1 is false (not_ownersQuiet_of_approve)"
  check (!ownersQuietB read t certs itemsA) "control, with the certificate: still false"

/-! ### 3. The signature premise, narrowed: a permit for another position is accepted -/

def scenarioPermit : IO Unit := do
  let t : U256 := (1 : Nat).toU256
  let t2 : U256 := (2 : Nat).toU256
  IO.println "== 3. NoPermitAccepted for position 1: a permit for position 2 accepted; control: a permit for 1 accepted"
  let w ← sessionOn world0 [mgr (callInitialize keyA sqrt0)]
  let w1 ← Blanc.V4.Witness.Withdrawal.mintTo w (tickIx (-600)) (tickIx 1200) testEOA
  let w2 ← Blanc.V4.Witness.Withdrawal.mintTo w1 (tickIx (-600)) (tickIx 1200) testEOA
  check (Lp.owner w2 t == testEOA && Lp.owner w2 t2 == testEOA) "positions 1 and 2 belong to the owner (testEOA)"
  let stranger := Nat.toAddress 0x5f7a9e00
  let domain ← match runCall w2 stranger Posm.addr 0 (sel4 "DOMAIN_SEPARATOR()") with
    | .success out .. => pure (wordAt out 0)
    | _ => throw (IO.userError "DOMAIN_SEPARATOR failed")
  -- honest: the permit is for position 2
  let rH ← IO.ofExcept ((ran? w2 stranger Posm.addr 0
    (Blanc.V4.Witness.Withdrawal.permitData domain bob 2 0 Additions.deadline)).mapError IO.userError)
  let itemsH : List Item := [.call rH.made rH.inside rH.after]
  check (Lp.approved rH.after t2 == bob) "the permit for position 2 approved bob for position 2"
  check (permitAcceptedB testEOA t2 rH.made) "PermitAccepted for position 2 holds of the call (permitAcceptedB_iff)"
  check (noPermitB testEOA t itemsH) "honest: NoPermitAccepted testEOA 1 holds, the narrowed premise does not count the other position (noPermit_of_check)"
  check (!noPermitB testEOA t2 itemsH) "the same call is a permit for position 2, which NoPermitAccepted for 2 counts"
  -- control: the permit is for position 1
  let rC ← IO.ofExcept ((ran? w2 stranger Posm.addr 0
    (Blanc.V4.Witness.Withdrawal.permitData domain bob 1 0 Additions.deadline)).mapError IO.userError)
  let itemsC : List Item := [.call rC.made rC.inside rC.after]
  check (permitAcceptedB testEOA t rC.made) "control: PermitAccepted for position 1 holds of the call"
  check (!noPermitB testEOA t itemsC) "control: NoPermitAccepted testEOA 1 is false (the check fails)"

#eval show IO Unit from do
  scenarioWithdrawal
  scenarioConduct
  scenarioPermit
  IO.println "== the companion's conclusion, the conduct premise and the signature premise: every check holds and every control bites"

end Blanc.V4.Witness.IntegritySpanRuns
