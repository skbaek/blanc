import Blanc.Uniswap.V4.Solvency

/-!
# Uniswap v4 solvency: the headline, over one flat execution trace (superseded)

**Superseded** by `SolvencyProposed.lean`, which reads execution as calls containing what their
code did and leaves out what a failed call did. Kept for comparison, with its proofs in
`SolvencyProposedV4Proofs.lean`.

A draft for the user's review (fourth form; the earlier ones are `SolvencyProposedV1.lean`,
`SolvencyProposedV2.lean` and `SolvencyProposedV3.lean`). Nothing here is frozen. Written against
Blanc `9e21dc644` (Jaune `eadc6fcf1`).

## The rule this file follows

Start at a statement in section 6 and open every name you do not know, then every name in what
you opened, and so on. Everything you can reach that way is the statement's **assurance surface**.
The surface is to hold as few project-local ideas as it can, and none that expose detail the
property does not need. The rule is applied to every definition, Jaune's as well as Blanc's.

The earlier forms failed it in two ways: through the project's list of points
(`History.Place`), and through Jaune's views of a frame run (`Frame.Run.Kept`, `Visit`,
`eventsFrom`), which walk every instruction with bookkeeping these statements do not use. This
form has neither. It reads execution through **one** definition, the trace of section 1:

* an **instruction** about to execute, in its call context and machine state;
* a **call** that starts, and the same call when it is over;
* the **end of a block**.

Every premise and the conclusion read that one trace. Under it the reader meets Jaune's record of
one call's execution (`Frame.Run`: its seven constructors are one instruction, a call that
completes at once, a call that runs code, and the ways a frame ends), a transaction's top-level
call (`Root`), a block's execution (`Block.Run`), and a history (`History`).

`SolvencyProposedProofs.lean` checks the rule by machine and proves what can be proved today.
Points, places and Jaune's views are used freely there: a proof is not part of the surface.

## What is proved and what is not

* `v4_solvent_ether_headline` is **proved** from the frozen `v4_solvent_ether`
  (`ether_headline_of_frozen`).
* `v4_solvent_headline` is a **statement only**. Every premise but the token premise is bridged
  to the frozen one it replaces, so the token premise is the only gap
  (`token_headline_with_frozen_premise`). The token premise (section 4) watches the manager's
  balance at every item of the trace, instructions included, as the frozen premise does at every
  point. The two differ where no code runs (a transaction's fee and deletion bookkeeping, system
  operations, withdrawals): the frozen premise watches each such change, this one only the net
  change from one item to the next. No bridge between the two is proved, and the premise has not
  been run on a concrete history.

## What this form gives up, against the frozen statements

* The manager's deployment is read at the end of a transaction, where the frozen statements
  allow any quiet place (the return of the creating call, for one).
* Observations start in the block after the deployment's.
* The hash premise covers everything the manager hashed in the history, not a stretch of it.
-/

namespace Blanc.V4.HeadlineV4

open Jaune Blanc.Chain Blanc.V4

/-! ## 1. The trace -/

/-- **A call**, as a call tracer shows it. -/
structure Call where
  /-- The call context of the code that made the call; none for a transaction's own top-level
  call and for a system call. -/
  caller : Option CallContext
  /-- What was sent: a call or a creation, and the context the callee runs in (sender, recipient,
  value, input, whether static). -/
  message : Message
  /-- Whether the callee's code ran. A precompile, an account with no code, and a creation with
  empty code complete at once, and so does a call refused on entry. -/
  ranCode : Bool
  /-- The world the call starts in: the caller's, with the call's value moved. -/
  start : World
  /-- How the call ended: success with its output and world, a revert, or a failure. -/
  result : Except Fault Frame.Result
  /-- Neither this call nor any call around it failed, so what it did is still there when its
  transaction ends. -/
  stands : Bool

/-- A result is a success. -/
def succeeded : Except Fault Frame.Result → Bool
  | .ok (.success ..) => true
  | _ => false

/-- **One item of an execution trace.** -/
inductive TraceItem where
  /-- An instruction is about to execute: its program counter, call context and machine state. -/
  | step (before : Frame.Running)
  /-- A call starts. -/
  | enter (call : Call)
  /-- That call is over. `after` is the world its caller finds, rolled back if the call did not
  succeed; for a top-level call, the world its settlement leaves. -/
  | leave (call : Call) (after : World)
  /-- A block has ended, in this world. -/
  | blockEnd (world : World)

/-- The world at an item. -/
def TraceItem.world : TraceItem → World
  | .step before => before.state.world
  | .enter call => call.start
  | .leave _ w | .blockEnd w => w

/-- **The trace of one frame's run**, in order. `standing` says whether the frame and every call
around it succeed. Each instruction is an item; an instruction that makes a call is followed by
the call's start, the trace of the callee's code if it ran, and the call's end. -/
def frameTrace (standing : Bool) {r e} (t : Frame.Run r e) : List TraceItem :=
  match t with
  | .stop _ => []
  | .halt _ => [.step r]
  | .next _ rest => .step r :: frameTrace standing rest
  | .callDone (child := f) (result := res) (state := s) _ _ _ rest =>
    let call : Call := ⟨some r.context, f.message, false, f.enteredWorld, res, standing && succeeded res⟩
    .step r :: .enter call :: .leave call s.world :: frameTrace standing rest
  | .callDoneEnd (child := f) (result := res) (out := out) _ _ _ =>
    -- The callee completed at once and the caller failed taking its reply.
    let call : Call := ⟨some r.context, f.message, false, f.enteredWorld, res, false⟩
    [.step r, .enter call, .leave call ((exitWorld? out).getD r.state.world)]
  | .callRan (child := f) (cr := cr) (raw := raw) (state := s) _ _ child _ rest =>
    let res := raw >>= settle f
    let call : Call := ⟨some r.context, f.message, true, cr.state.world, res, standing && succeeded res⟩
    .step r :: .enter call ::
      (frameTrace call.stands child ++ .leave call s.world :: frameTrace standing rest)
  | .callRanEnd (child := f) (cr := cr) (raw := raw) (out := out) _ _ child _ =>
    -- The callee ran and the caller failed taking its reply.
    let call : Call := ⟨some r.context, f.message, true, cr.state.world, raw >>= settle f, false⟩
    .step r :: .enter call ::
      (frameTrace false child ++ [.leave call ((exitWorld? out).getD r.state.world)])
termination_by sizeOf t

/-- The trace of a top-level call that runs code: its start, the trace of its code, its end. -/
def rootTrace (root : Root) : List TraceItem :=
  let call : Call :=
    ⟨none, root.frame.message, true, root.running.state.world, root.settled, succeeded root.settled⟩
  .enter call :: (frameTrace call.stands root.run ++ [.leave call (settledWorld root)])

/-- **The trace of a block**: the trace of each top-level call that runs code, in order (the
transactions' calls and the system calls), then the block's end. Between transactions transient
storage is empty (`stateWorld`). -/
def blockTrace {cfg : ChainConfig} (r : Block.Run cfg) : List TraceItem :=
  r.body.roots.flatMap rootTrace ++ [.blockEnd (stateWorld r.post.state)]

/-- **The trace of blocks `k` through `n` of a history.** -/
def trace (hist : History) (k n : Nat) : List TraceItem :=
  ((hist.runs.drop k).take (n + 1 - k)).flatMap blockTrace

/-! ## 2. Where the conclusion is read -/

/-- **A world observed in block `n` of a history**: the world when the block ends, or the world
that a call of the block starts in, for a call that ran code and stands. -/
inductive ObservedIn (hist : History) (n : Nat) : World → Prop
  | blockEnd (inHist : n < hist.runs.length) : ObservedIn hist n (stateWorld hist.runs[n].post.state)
  | callStart (inHist : n < hist.runs.length) (call : Call)
      (inBlock : .enter call ∈ blockTrace hist.runs[n]) (ranCode : call.ranCode = true)
      (stands : call.stands = true) : ObservedIn hist n call.start

/-- **Solvent in a token**, for chosen holders and positions: their claim tokens of it, the
accrued protocol fees in it, and the positions' claims in it are covered by the manager's balance
of it. -/
def Solvent (c : Token) (w : World) (holders : Finset Address) (positions : Finset Pos) : Prop :=
  obligations w c.addr holders positions ≤ c.balance w manager

/-- **Solvent in native ether** (currency `0`): the same, against the manager's ether balance. -/
def SolventInEther (w : World) (holders : Finset Address) (positions : Finset Pos) : Prop :=
  obligations w 0 holders positions ≤ etherBalance w

/-! ## 3. The deployment -/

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

/-! ## 4. The token premise -/

/-- The amount, if the call is a `transfer(to, amount)` of the token sent by the holder's own
code: a plain call to the token, not static and not a delegate call. -/
def Call.transferBy? (holder tok : Address) (call : Call) : Option Nat :=
  match call.caller, call.message.kind with
  | some ctx, .call =>
    if RunsAs holder ctx = true ∧ call.message.context.isStatic = false ∧
        call.message.context.recipient = tok ∧ tok ≠ holder ∧
        calldataSelector call.message.context.calldata = selTransfer then
      some (calldataWord call.message.context.calldata 1)
    else none
  | _, _ => none

/-- The call is the holder's own code asking the token `balanceOf(holder)`. -/
def Call.IsBalanceQueryBy (holder tok : Address) (call : Call) : Prop :=
  ∃ ctx, call.caller = some ctx ∧ RunsAs holder ctx = true ∧ call.message.kind = .call ∧
    call.message.context.recipient = tok ∧
    calldataSelector call.message.context.calldata = selBalanceOf ∧
    calldataWord call.message.context.calldata 0 = holder.toU256.toNat

/-- The item is the end of a call that did not succeed, so the world was rolled back to reach it. -/
def TraceItem.rolledBack : TraceItem → Bool
  | .leave call _ => !succeeded call.result
  | _ => false

/-- What a walk along a trace remembers: the world at the item before; for each call in progress
(innermost first), what it may still take if it is a `transfer` by the holder, else nothing; and,
for each call in progress, those amounts as they were when it started. -/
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

/-- Arriving at an item. A fall of the balance since the item before is taken from the innermost
transfer in progress, unless the item is a rollback. A call that starts is added, with its amount
if it is a `transfer` of the token by the holder. A call that is over is removed; if it did not
succeed, the amounts of the calls around it go back to what they were when it started. -/
def Walk.arrive (holder tok : Address) (bal : World → Nat) (s : Walk) (item : TraceItem) : Walk :=
  let charged := match s.prev with
    | some w =>
      if item.rolledBack = false ∧ bal item.world < bal w then
        chargeInnermost (bal w - bal item.world) s.mayTake
      else s.mayTake
    | none => s.mayTake
  match item with
  | .enter call =>
    { prev := some call.start,
      mayTake := call.transferBy? holder tok :: charged,
      saved := charged :: s.saved }
  | .leave call after =>
    { prev := some after,
      mayTake := if succeeded call.result then charged.tail else s.saved.head?.getD [],
      saved := s.saved.tail }
  | .step _ | .blockEnd _ => { s with prev := some item.world, mayTake := charged }

/-- The premise at one item, from the walk before it. (1) **Every fall is covered**: if the
holder's balance is lower than at the item before, and this is not a rollback, a `transfer` by
the holder is in progress and the fall is at most what the innermost one may still take.
(2) **Each answer is true**: when a `balanceOf(holder)` call by the holder is over and its reply
is decoded, the reply is the holder's balance in the world the call started in. -/
def HonestAt (holder : Address) (c : Token) (s : Walk) (item : TraceItem) : Prop :=
  let bal := fun w => c.balance w holder
  (∀ w, s.prev = some w → item.rolledBack = false → bal item.world < bal w →
      ∃ a, innermost s.mayTake = some a ∧ bal w - bal item.world ≤ a) ∧
  match item with
  | .leave call _ =>
    call.IsBalanceQueryBy holder c.addr →
      ∀ x, decodedWord? call.result = some x → x = bal call.start
  | _ => True

/-- **The token is honest towards the manager in blocks `k` through `n`**: along their trace,
instruction by instruction, the manager's balance goes down only while the manager itself is
sending a `transfer`, by no more in total than the transfer's amount, and each `balanceOf` the
manager asks about itself is answered truly. -/
def TokenHonest (c : Token) (hist : History) (k n : Nat) : Prop :=
  ∀ (j : Nat) (item : TraceItem), (trace hist k n)[j]? = some item →
    HonestAt manager c
      (((trace hist k n).take j).foldl (Walk.arrive manager c.addr fun w => c.balance w manager) {})
      item

/-! ## 5. The hash premise and the ether premise -/

/-- The input of a `KECCAK256` instruction about to execute, read from memory; none for any
other instruction. -/
def hashInput? (before : Frame.Running) : Option Bytes :=
  match before.getOp, before.state.machine.stack with
  | some (.next (.plain .keccak256)), off :: size :: _ =>
    some (before.state.machine.memory.read off.toNat size.toNat).1
  | _, _ => none

/-- What the manager's code hashes at an item: the input, if the item is a `KECCAK256`
instruction in code running as the manager. -/
def TraceItem.managerHash? : TraceItem → Option Bytes
  | .step before => if RunsAs manager before.context = true then hashInput? before else none
  | _ => none

/-- **Everything the manager hashed in a history**, reverted calls included. -/
def managerHashed (hist : History) : List Bytes :=
  hist.runs.flatMap fun r => (blockTrace r).filterMap TraceItem.managerHash?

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

/-! ## 6. The statements -/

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

end Blanc.V4.HeadlineV4
