import Blanc.Uniswap.V4.Solvency

/-!
# Uniswap v4 solvency: the headline, with no places anywhere under it

A superseded draft (third form), kept for comparison: its surface reaches Jaune's frame-run views.
The current form is `SolvencyProposed.lean`. Earlier ones: `SolvencyProposedV1.lean` and
`SolvencyProposedV2.lean`. Nothing here is frozen, and nothing is proved about this form any
more: `SolvencyProposedProofs.lean` now serves the current form, and the references to it below
describe how things stood. Written against Blanc `9e21dc644` (Jaune
`eadc6fcf1`).

## The rule this file follows

Start at a statement in section 5 and open every name you do not know, then every name in what
you opened, and so on. Everything you can reach that way is the statement's **assurance surface**.
This file is written so that the surface never reaches the project's list of points
(`Blanc.Chain.Point`, `History.points`, `History.Place`). It stops at words an EVM reader has:

* a **history**: blocks executed from a starting state (`Jaune.History`);
* the **state after a block** and the **state after a transaction**;
* a **call**, the world it starts in, whether it is reverted, the message it carries and what it
  returns;
* an executed **instruction**, for the one premise about `KECCAK256`;
* **storage**, **transient storage**, **code**, **balance**.

`SolvencyProposedProofs.lean` checks the rule by machine (`#assert_place_free`) and proves what
can be proved today. Places are used freely there: a proof is not part of the surface.

## What is proved and what is not

* `v4_solvent_ether_headline` is **proved** from the frozen `v4_solvent_ether`
  (`ether_headline_of_frozen`).
* `v4_solvent_headline` is a **statement only**. Its token premise (section 3) watches the
  manager's balance at call boundaries. The frozen premise watches it at every instruction and
  so rules out falls this one does not see; the frozen theorem therefore does not give this one,
  and the accounting has to be proved again for it. It is unreviewed and has not been run on a
  concrete history. Whether to do that is the user's decision; the
  alternative is in the proofs file's header.

## What this form gives up, against the frozen statements

* The manager's deployment is read at the end of a transaction, where the frozen statements
  allow any quiet place (the return of the creating call, for one).
* Observations start in the block after the deployment's.
* The hash premise covers everything the manager hashed in the history, not a stretch of it.
-/

namespace Blanc.V4.HeadlineV3

open Jaune Blanc.Chain Blanc.V4

/-! ## 1. Where the conclusion is read -/

/-- **A world observed in block `n` of a history**: the world when the block ends, or the world
that a call of the block starts in, for a call that is never reverted (neither the call, nor a
call enclosing it, nor its transaction). Between transactions transient storage is empty
(`stateWorld`). -/
inductive ObservedIn (hist : History) (n : Nat) : World → Prop
  | blockEnd (inHist : n < hist.runs.length) : ObservedIn hist n (stateWorld hist.runs[n].post.state)
  | callStart (inHist : n < hist.runs.length) (call : Frame.Run.Kept)
      (committed : call ∈ hist.runs[n].body.frames) : ObservedIn hist n call.node.start.state.world

/-- **Solvent in a token**, for chosen holders and positions: their claim tokens of it, the
accrued protocol fees in it, and the positions' claims in it are covered by the manager's balance
of it. -/
def Solvent (c : Token) (w : World) (holders : Finset Address) (positions : Finset Pos) : Prop :=
  obligations w c.addr holders positions ≤ c.balance w manager

/-- **Solvent in native ether** (currency `0`): the same, against the manager's ether balance. -/
def SolventInEther (w : World) (holders : Finset Address) (positions : Finset Pos) : Prop :=
  obligations w 0 holders positions ≤ etherBalance w

/-! ## 2. The deployment -/

/-- **The manager's account as its deployment leaves it**, in a state: it holds the manager's
runtime code, and every storage slot other than the owner's holds zero. -/
def FreshManager (s : State) : Prop :=
  s.getCode manager = managerCode ∧
    ∀ k < 2 ^ 256, k = ownerSlot ∨ sload manager (stateWorld s) k = 0

/-- **Block `k` of the history deploys the manager**: the state after one of the block's
transactions has the manager's account as its deployment leaves it. -/
def DeploysManager (hist : History) (k : Nat) : Prop :=
  ∃ (inHist : k < hist.runs.length) (tx : Transaction.Result),
    Body.OperationResult.transaction tx ∈ hist.runs[k].body.operationResults ∧ FreshManager tx.state

/-! ## 3. The token premise, at call boundaries -/

/-- **One event of a call trace.** -/
inductive CallEvent where
  /-- A call that runs code starts. `caller` is the call context of the frame that made it (none
  for a transaction's own top-level call); `call` is the message, its result, and whether its
  effects stand; `world` is the world its first instruction finds. -/
  | enter (caller : Option CallContext) (call : Spawn) (world : World)
  /-- That call has returned. `world` is the world its caller finds, after the rollback if the
  call failed; for a top-level call, the world its settlement leaves. -/
  | leave (caller : Option CallContext) (call : Spawn) (world : World)
  /-- A block has ended. -/
  | blockEnd (world : World)

/-- The world at an event. -/
def CallEvent.world : CallEvent → World
  | .enter _ _ w | .leave _ _ w | .blockEnd w => w

/-- The event is the return of a call that failed, so the world was rolled back to reach it. -/
def CallEvent.rolledBack : CallEvent → Bool
  | .leave _ call _ => !call.committed
  | _ => false

/-- The call events inside one frame's run, in order: for each call the frame makes that runs
code, its start, the events inside it, and its return. A call that finishes at once (a
precompile, a plain ether transfer) is no event. -/
def frameCallEvents {r e} (t : Frame.Run r e) : List CallEvent :=
  match t with
  | .stop _ | .halt _ | .callDoneEnd .. => []
  | .next _ rest => frameCallEvents rest
  | .callDone _ _ _ rest => frameCallEvents rest
  | .callRan (child := f) (cr := cr) (raw := raw) (state := s) _ _ child _ rest =>
    let call : Spawn := ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩
    .enter (some r.context) call cr.state.world ::
      (frameCallEvents child ++ .leave (some r.context) call s.world :: frameCallEvents rest)
  | .callRanEnd (child := f) (cr := cr) (raw := raw) (out := out) _ _ child _ =>
    let call : Spawn := ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩
    .enter (some r.context) call cr.state.world ::
      (frameCallEvents child ++ [.leave (some r.context) call ((exitWorld? out).getD r.state.world)])
termination_by sizeOf t

/-- The call events of a top-level call that runs code: its start, the events inside it, and its
return. -/
def rootCallEvents (root : Root) : List CallEvent :=
  let call : Spawn :=
    ⟨root.frame, root.settled, false, Frame.settlementCommits root.frame root.outcome⟩
  .enter none call root.running.state.world ::
    (frameCallEvents root.run ++ [.leave none call (settledWorld root)])

/-- **The call trace of blocks `k` through `n` of a history**: block by block, the call events of
each top-level call in order, then the block's end. -/
def callTrace (hist : History) (k n : Nat) : List CallEvent :=
  ((hist.runs.drop k).take (n + 1 - k)).flatMap fun r =>
    r.body.roots.flatMap rootCallEvents ++ [.blockEnd (stateWorld r.post.state)]

/-- What a walk along a call trace remembers: the world at the event before; for each call in
progress (innermost first), what it may still take if it is a `transfer` by the holder, else
nothing; and, for each call in progress, those amounts as they were when it started. -/
structure Walk where
  prev : Option World := none
  mayTake : List (Option Nat) := []
  saved : List (List (Option Nat)) := []

/-- What the innermost transfer in progress may still take. -/
def innermost : List (Option Nat) → Option Nat
  | [] => none
  | some a :: _ => some a
  | none :: rest => innermost rest

/-- Take `f` from what the innermost transfer in progress may still take. -/
def chargeInnermost (f : Nat) : List (Option Nat) → List (Option Nat)
  | [] => []
  | some a :: rest => some (a - f) :: rest
  | none :: rest => none :: chargeInnermost f rest

/-- Arriving at an event. A fall of the balance since the event before is taken from the
innermost transfer in progress, unless the event is a rollback. A call that starts is added, with
its amount if it is a `transfer` of the token by the holder. A call that returns is removed; if
it failed, the amounts of the calls around it go back to what they were when it started. -/
def Walk.arrive (holder tok : Address) (bal : World → Nat) (s : Walk) (ev : CallEvent) : Walk :=
  let charged := match s.prev with
    | some w =>
      if ev.rolledBack = false ∧ bal ev.world < bal w then chargeInnermost (bal w - bal ev.world) s.mayTake
      else s.mayTake
    | none => s.mayTake
  match ev with
  | .enter caller call world =>
    { prev := some world,
      mayTake := (caller.bind fun ctx => transferAmount? holder tok ctx call) :: charged,
      saved := charged :: s.saved }
  | .leave _ call world =>
    { prev := some world,
      mayTake := if call.committed then charged.tail else s.saved.head?.getD [],
      saved := s.saved.tail }
  | .blockEnd world => { s with prev := some world, mayTake := charged }

/-- The premise at one event, from the walk before it. (1) **Every fall is covered**: if the
holder's balance is lower than at the event before, and this is not a rollback, a `transfer` by
the holder is in progress and the fall is at most what the innermost one may still take.
(2) **Each answer is true**: a `balanceOf(holder)` call by the holder that returns here, and whose
reply is decoded, returns the holder's balance in the world the call started in. -/
def HonestAt (holder : Address) (c : Token) (s : Walk) (ev : CallEvent) : Prop :=
  let bal := fun w => c.balance w holder
  (∀ w, s.prev = some w → ev.rolledBack = false → bal ev.world < bal w →
      ∃ a, innermost s.mayTake = some a ∧ bal w - bal ev.world ≤ a) ∧
  match ev with
  | .leave (some ctx) call _ =>
    IsBalanceQuery holder c.addr ctx call →
      ∀ x, decodedWord? call.result = some x → x = bal call.child.enteredWorld
  | _ => True

/-- **The token is honest towards the manager in blocks `k` through `n`**: along their call
trace, the manager's balance goes down only while the manager itself is sending a `transfer`, by
no more in total than the transfer's amount, and each `balanceOf` the manager asks about itself
is answered truly. -/
def TokenHonest (c : Token) (hist : History) (k n : Nat) : Prop :=
  ∀ (j : Nat) (ev : CallEvent), (callTrace hist k n)[j]? = some ev →
    HonestAt manager c
      (((callTrace hist k n).take j).foldl (Walk.arrive manager c.addr fun w => c.balance w manager) {})
      ev

/-! ## 4. The hash premise and the ether premise -/

/-- **Everything the manager hashed in a history**: the input of every `KECCAK256` instruction
executed by code running as the manager, in every top-level call, reverted calls included. -/
def managerHashed (hist : History) : List Bytes :=
  hist.roots.flatMap fun root =>
    root.run.visits.filterMap fun v =>
      if RunsAs manager v.node.start.context = true then hashedAt? v else none

/-- **No storage slot collides**: among what the manager hashed in the history, the listed
preimages of the slots the conclusion reads, and the manager's four constant preimages, any two
storage words that coincide come from the same preimage at the same offset, and none is one of
the manager's seven plain slots. A collision assumption about `keccak256`. -/
def NoSlotCollision (hist : History) (listed : Finset Bytes) : Prop :=
  let all := managerHashed hist ++ listed.toList ++ constantPres
  (∀ x ∈ all, ∀ y ∈ all, ∀ i ∈ slotOffsets, ∀ j ∈ slotOffsets,
      hashSlot x i = hashSlot y j → x = y ∧ i = j) ∧
    ∀ x ∈ all, ∀ i ∈ slotOffsets, ∀ m < plainSlots, hashSlot x i ≠ m

/-- **The ether in existence fits in a word**, from block `k` on: in every such block, the ether
in existence when the block starts, plus the validator withdrawals it pays, is below `2^256`
wei. -/
def EtherFitsFrom (hist : History) (k : Nat) : Prop :=
  ∀ (i : Nat) (_ : i < hist.runs.length), k ≤ i →
    totalEther hist.runs[i].parent.state + withdrawalTotal hist.runs[i].block.withdrawals < 2 ^ 256

/-! ## 5. The statements -/

/-- **Uniswap v4 solvency** (token). In every history (Cancun through BPO2) whose block `k`
deploys the manager, at every world observed in a later block `n` at which the manager is locked:
if the token is honest towards the manager in blocks `k` through `n`, then for any holders and
any positions whose storage slots do not collide, the manager is solvent in the token.

No premise is made about any hook, any caller, any other token, or the order of anything.

**Statement only**: see the file header. -/
def v4_solvent_headline : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (c : Token) (k n : Nat) (w : World),
    DeploysManager hist k → k < n → ObservedIn hist n w → Locked w →
    TokenHonest c hist k n →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      NoSlotCollision hist (listedPre c.addr holders positions) →
      Solvent c w holders positions

/-- **Uniswap v4 solvency** (native ether): the same, with the ether premise in place of the token
premise. **Proved** from the frozen `v4_solvent_ether` (`ether_headline_of_frozen`,
`SolvencyProposedProofs.lean`). -/
def v4_solvent_ether_headline : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (k n : Nat) (w : World),
    DeploysManager hist k → k < n → ObservedIn hist n w → Locked w →
    EtherFitsFrom hist k →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      NoSlotCollision hist (listedPre 0 holders positions) →
      SolventInEther w holders positions

end Blanc.V4.HeadlineV3
