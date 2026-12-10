import Blanc.Uniswap.V4.Exec.Review2CheckReading
import Blanc.Uniswap.V4.Exec.WitnessReview2Setup

/-! # Payment after a swap since a recorded block-end reading

The empty first block provides the origin of the pool's moment list. The second block mints
the position and the third swaps against it. The holder reads after the mint. A subsequent
signed fee collection should pay exactly the fee earned by the intervening swap.
-/

namespace Blanc.V4.Witness.Review2

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline
open Blanc.V4.Witness.Withdrawal

private def appendBlock (hist : History) (offset : Nat) (txs : List Jaune.Transaction) :
    IO History := do
  let b ← IO.ofExcept ((sealBlock hist.now (Data.blockTimestamp + offset) (2 + offset) 2 [] txs).mapError IO.userError)
  IO.ofExcept ((extendHistory hist b).mapError IO.userError)

#eval show IO Unit from do
  let w := Additions.withPosm initWorld
  let w := withAccount w testEOA 0 (10 ^ 24) ByteArray.empty
  let w := withAccount w recipientR 1 0 ByteArray.empty
  let w ← Additions.sessionOn w [mgr (callInitialize Additions.keyA Additions.sqrt0)]
  let first ← appendBlock (histOf w.state) 0 []
  let mint := additionRequest (.unlocking noDeadline)
    (.mint Additions.keyA (tickIx (-600)) (tickIx 1200) testEOA) (askL big) Additions.paySettling
  let minted ← appendBlock first 12 [withdrawalTx first.now.state mint]
  let data ← IO.ofExcept ((sessionData minted.now.state
    [mgr (callSwap Additions.keyA true (-(10 ^ 16)) (Blanc.CL.TickMath.sqrtPriceAtTick (-6000)))
      (delta := true)]).mapError IO.userError)
  let hist ← appendBlock minted 24 [withdrawalTx minted.now.state data router]
  if hb : 1 < hist.runs.length then
    let read := stateWorld hist.runs[1].post.state
    have _atEnd : AtBlockEnd hist 1 read := ⟨hb, rfl⟩
    let held := holdingAt read 1
    check (held.liquidity == L && held.owner == testEOA) "block-end position minted to the signer"
    let ask : Ask := Ask.canonical 0 recipientR ⟨0, 0⟩
    let tx := withdrawalTx hist.now.state (requestFor held 0 recipientR noDeadline)
    let closed ← appendBlock hist 36 [tx]
    let some finalBlock := closed.runs.getLast? | throw (IO.userError "missing withdrawal block")
    let landing ← IO.ofExcept ((landingWithBlock hist finalBlock.body.context).mapError IO.userError)
    let r ← IO.ofExcept ((runTx landing tx).mapError IO.userError)
    let kept := executionDid r.execution
    let before := momentsOnPool hist held.pool 0
    let place := blockEndPlace hist held.pool 0 1
    let moments := momentsThrough hist held.pool 0 landing r.execution
    let count := before.length - place
    let x := Lp.position read held.t
    let .ok credited := creditedFrom moments x .token0 place count
      | throw (IO.userError "fee computation failed")
    check (0 < credited.toNat && accruedGrowth read x .token0 == 0)
      "the fee was earned after the reading"
    if hp : paidAfterHistoryB before place held ask read (didSoFar landing) kept = true then
      have _paid : PaidFromReading held ask read moments place kept := paidAfterHistory_of_check hp
      IO.println s!"PaidFromReading: place={place}, intervening moments={count}, token0 growth credited={credited.toNat}"
    else throw (IO.userError "PaidFromReading failed for an intervening swap")
    if hw : withdrawnInB books held ask r.execution.settled kept = true then
      have _withdrawn : Withdrawn books held ask landing tx r.execution :=
        ⟨r.ran, (withdrawnInB_iff ..).mp hw⟩
      let prior := stateWorld hist.now.state
      let after := stateWorld r.post
      let fee := credited.toNat * held.liquidity / 2 ^ 128
      check (0 < fee && etherOf after recipientR == etherOf prior recipientR + fee &&
        tokenOf after recipientR == tokenOf prior recipientR)
        s!"Withdrawn: ether fee={fee}, token fee=0"
      let sealedWorld := stateWorld closed.now.state
      check (etherOf sealedWorld recipientR == etherOf after recipientR &&
        tokenOf sealedWorld recipientR == tokenOf after recipientR)
        "the balances agree with the completed fourth block"
      check (!paidAtFirstB held ask read (didSoFar landing) kept)
        "omitting the intervening swap rejects the same successful receipt"
    else throw (IO.userError "WithdrawnIn failed")
  else throw (IO.userError "missing reading block")

end Blanc.V4.Witness.Review2
