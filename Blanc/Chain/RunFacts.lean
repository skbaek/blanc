import Blanc.Chain.History

/-!
# Facts about Jaune's frame-run views, faults in kept blocks, and transaction settlement

General facts about Jaune's records that the history-level induction reads (goal
`blanc-uniswap-line-v1`, unit hist-a), each first stated as a proposition (`…Statement`) and then
proved. Nothing here names a contract.

* **J5** (`Frame.Run.events_subtree_contiguous`). In `Frame.Run.events t`, the events of a frame
  are contiguous: after a frame-start visit `v` come exactly the events of `v`'s own frame run
  (`Frame.Run.eventsFrom v.node.run …`), every one of them on a path extending `v.path`, and the
  next event, if any, is the return boundary `.exit c` of the call site `c` that spawned the
  frame (whose path is `v.path` without its last index, so it does not extend `v.path`).
* **J6** (`Frame.Run.events_exit_head`). Every return boundary `.exit c` of `events t` is emitted
  after a call that ran code: `c`'s first transition is `callRan` or `callRanEnd`.
* **J7** (no fault in a kept block). Every root of a kept block's run ends without a fault, and so
  does every node of its run.
* **J8** (`settleRun`'s sub-steps). The last settlement sub-step of a kept block's transaction, as
  `Blanc.Chain.txPoints` computes it from the run's record, is the transaction's resulting state.
-/

namespace Blanc.Chain

open Jaune

/-! ## Statements -/

/-- The path of an event: a visit's own, a return boundary's caller's. -/
def eventPath : Frame.Run.Event → List Nat
  | .visit v => v.path
  | .exit c => c.path

/-- **J5.** The events after a frame-start visit `v` are `v`'s own frame's events, all on paths
extending `v.path`, followed by the matching return boundary (or the end, for the root). -/
def SubtreeContiguousStatement : Prop :=
  ∀ (r : Frame.Running) (out : Except Fault Frame.Exit) (t : Frame.Run r (.exit out))
    (pre post : List Frame.Run.Event) (v : Frame.Run.Visit),
    Frame.Run.events t = pre ++ .visit v :: post → v.frameStart = true →
      ∃ inside after, post = inside ++ after ∧
        Frame.Run.eventsFrom v.node.run v.path v.kept true v.enclosing 0 = .visit v :: inside ∧
        (∀ e ∈ inside, v.path <+: eventPath e) ∧
        (after = [] ∨ ∃ c rest i, after = .exit c :: rest ∧ v.path = c.path ++ [i])

/-- **J6.** A return boundary follows a call that ran code. -/
def ExitHeadStatement : Prop :=
  ∀ (r : Frame.Running) (out : Except Fault Frame.Exit) (t : Frame.Run r (.exit out))
    (c : Frame.Run.Visit), Frame.Run.Event.exit c ∈ Frame.Run.events t →
      (∃ f cr raw pc s, c.node.head = .callRan f cr raw pc s) ∨
        (∃ f cr raw o, c.node.head = .callRanEnd f cr raw o)

/-- **J7.** No root of a kept block faults, and no node of its run does. -/
def KeptFaultFreeStatement : Prop :=
  ∀ (kb : KeptBlock) (root : Root), root ∈ kb.run.roots →
    (∃ e, root.outcome = .ok e) ∧ ∀ v ∈ Frame.Run.visits root.run, ∃ e, v.node.exit = .ok e

/-- The state after the last settlement sub-step, as `txPoints` computes the sub-steps. -/
def txSettledState (run : TransactionRun) : State :=
  let block := run.entry.message.context.block
  let effects := run.message.settlement run.entry
  let s1 := effects.state.addBalance run.sender
    (run.gasSettlement.gasLeft * run.effectiveGasPrice).toU256
  let s2 := s1.addBalance block.coinbase
    (run.gasSettlement.gasUsed * (run.effectiveGasPrice - block.baseFeePerGas)).toU256
  let s3 := (effects.accountsToDelete.toList.scanl (selfDestructStep block.rules) s2).getLast?.getD s2
  (effects.touchedAccounts.toList.scanl (sweepStep block.rules) s3).getLast?.getD s3

/-- **J8.** The settlement sub-steps the history records end at the transaction's state. -/
def SettleStepsStatement : Prop :=
  ∀ (kb : KeptBlock) (run : TransactionRun), BodyOperationRun.transaction run ∈ kb.run.operationRuns →
    txSettledState run = run.state

end Blanc.Chain
