import Blanc.Uniswap.V4.Exec.Review2CheckReading
import Blanc.Uniswap.V4.Exec.Review2CheckRemoval
import Blanc.Uniswap.V4.Exec.WitnessReview2Setup

/-! # Successful signed withdrawals against the removal and payment drafts

Each reading uses the predecessor witness's empty history at the constructed world and
its fresh block in progress. The pool's first operation after the reading is the removal.
The positive-minimum request is a separate transaction from the ordinary zero-minimum request.
-/

namespace Blanc.V4.Witness.Review2

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline
open Blanc.V4.Witness.Withdrawal

private theorem pays_from_fixture {σ : State} (held : Holding) (ask : Ask)
    (landing : BlockInProgress (histOf σ)) (ex : TopLevel.Execution)
    (h : paidAtFirstB held ask (stateWorld σ) (didSoFar landing) (executionDid ex) = true) :
    PaidFromReading held ask (stateWorld σ) (momentsThrough (histOf σ) held.pool 0 landing ex)
      (blockEndPlace (histOf σ) held.pool 0 0) (executionDid ex) :=
  paidAtFirst_of_check h

private def verifyRun (label : String) (σ : State) (amount : Word128) (min0 min1 : Word128)
    (previousRead : Option World := none) (t : U256 := 1) : IO State := do
  let read := stateWorld σ
  let held := holdingAt read t
  let ask : Ask := Ask.canonical amount.val recipientR ⟨0, 0⟩
  let req : RemoveAsk := ⟨amount, min0, min1, [], by decide⟩
  let pay : Payment := ⟨[], [⟨0x11, Lp.takePairParams 0 token recipientR⟩]⟩
  let entry := Entry.unlocking noDeadline
  let data := removalRequest entry held.t req pay
  let tx := withdrawalTx σ data
  let landing ← IO.ofExcept ((landingOf (histOf σ)).mapError IO.userError)
  let r ← IO.ofExcept ((runTx landing tx).mapError IO.userError)
  let kept := executionDid r.execution
  IO.println s!"{label}: amount={amount.val} minima=({min0.val}, {min1.val}) gas={r.gasUsed}"
  check ((data == requestFor held ask.amount ask.recipient noDeadline) == (min0 == 0 && min1 == 0))
    "requestFor encodes exactly the zero-minimum request in these runs"
  check (heldAsB read held) "HeldAs at the reading"
  check (Additions.paySettlesB pay) "Payment.Settles"
  check (sendsB tx r.admitted held ask == (min0 == 0 && min1 == 0))
    "the ordinary withdrawal request and sender match exactly in the zero-minimum runs"
  match kept with
  | .step _ => throw (IO.userError "expected a top-level call")
  | .call made inside after =>
    check (carriesRemovalB entry held.t req pay made) "CarriesRemoval"
    check (removedAsAskedB held.t req made inside after) "RemovedAsAsked"
    if min0 != 0 then
      let [liq] := Additions.liquidityCallsC kept | throw (IO.userError "expected one removal")
      let .ok (.success out ..) := liq.call.result | throw (IO.userError "expected successful removal")
      for side in [Side.token0, .token1] do
        let principal := (netOfFees out side).toNat
        let fee := feesReported out side
        let bound := Additions.w128 (principal + 1)
        check (0 < fee && bound.val == principal + 1)
          s!"side {side.idx.val}: principal={principal}, fee={fee}, comparison minimum={bound.val}"
        let excessive := match side with
          | .token0 => { req with min0 := bound }
          | .token1 => { req with min1 := bound }
        check (!removedAsAskedB held.t excessive made inside after)
          "one above the net credit fails RemovedAsAsked, even though the gross payment covers it"
        check (!carriesRemovalB entry held.t excessive pay made)
          "the signed call carries its original minimum"
    if hw : withdrawnInB books held ask r.execution.settled kept = true then
      have _withdrawn : Withdrawn books held ask landing tx r.execution :=
        ⟨r.ran, (withdrawnInB_iff ..).mp hw⟩
      IO.println "  ok: Withdrawn on the signed transaction"
    else throw (IO.userError "WithdrawnIn failed")
    if hp : paidAtFirstB held ask read (didSoFar landing) kept = true then
      have _paid := pays_from_fixture held ask landing r.execution hp
      IO.println "  ok: PaidFromReading on momentsThrough and blockEndPlace"
    else throw (IO.userError "payment from the reading failed")
    let wrong := { held with liquidity := held.liquidity + 1 }
    check (!paidAtFirstB wrong ask read (didSoFar landing) kept)
      "one unit added to the reported liquidity is rejected"
    if let some older := previousRead then
      check (!paidAtFirstB held ask older (didSoFar landing) kept)
        "substituting the pre-swap fee reading is rejected"
    let post := stateWorld r.post
    IO.println s!"  recipient received ether={etherOf post recipientR - etherOf read recipientR}, token={tokenOf post recipientR - tokenOf read recipientR}"
    return r.post

#eval show IO Unit from do
  let w := Additions.withPosm initWorld
  let w := withAccount w testEOA 0 (10 ^ 24) ByteArray.empty
  let w := withAccount w recipientR 1 0 ByteArray.empty
  let w ← Additions.sessionOn w [mgr (callInitialize Additions.keyA Additions.sqrt0)]
  -- The seven liquidity amounts and ranges of the predecessor fixture. The same owner
  -- holds them all here. Only direct, unsubscribed owner withdrawals are exercised.
  let mut minted := w
  let active := (tickIx (-600), tickIx 1200)
  let above := (tickIx 1200, tickIx 2400)
  let below := (tickIx (-2400), tickIx (-1200))
  for (lo, hi) in [active, active, above, below, active, active, active] do
    minted ← mintTo minted lo hi testEOA
  let w ← swapOn minted true
  let w ← swapOn w false
  let σ ← verifyRun "W1 fee collection" w.state 0 0 0 (some minted)
  let σ ← verifyRun "W2 partial removal" σ (4 * 10 ^ 17) 0 0
  let σ ← verifyRun "W3 full removal" σ (6 * 10 ^ 17) 0 0
  check (Lp.liquidity (stateWorld σ) 1 == 0) "the full removal exhausted the position"
  let σ ← verifyRun "W6 above-price removal" σ (10 ^ 18) 0 0 (t := 3)
  let _ ← verifyRun "W7 below-price removal" σ (5 * 10 ^ 17) 0 0 (t := 4)
  let _ ← verifyRun "positive minima and accrued fees" w.state (4 * 10 ^ 17) 1 2 (some minted)

end Blanc.V4.Witness.Review2
