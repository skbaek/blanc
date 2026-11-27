import Blanc.Uniswap.V4.Layout

/-!
# Histories and their places, on Jaune's kept histories and frame runs

A **history** is Jaune's `KeptHistory`: a list of accepted blocks (`KeptBlock`), each with the
Checked run of its body (`BlockRun.operationRuns`), under a chain configuration, every block under
a fork the manager has lived under (Cancun through BPO2). Nothing here re-executes anything: every
world below is read off a record Jaune's run already holds.

A **place** is a position in the history's list of points (`History.points`), never a visit taken
as a value (Jaune has no lemma that a run's visits are duplicate-free). The points are, block by
block, in the order of the block's operations (`BlockRun.operationRuns`, `Body.run`'s records):

* a **block tip** before the first block and after each block (`KeptBlock.post`);
* for a **transaction** (`TransactionRun`): the state it starts from (`tx.originalState`), the world
  after fee preparation (`entry.checkpoint`), the world after the authorisation list (the top
  frame's checkpoint), then the top-level run's points (below), then each sub-step of
  `Transaction.settleRun` in its order: the refund credit, the tip credit, each account
  `settleSelfDestructs` erases, each account `sweepTouchedAccounts` visits;
* for a **system call** or **request call** (`SystemRun`): its entry world and its top-level run's
  points, with no fee preparation and no settlement sub-steps (`BodyOperationRun.enteredRoot`
  returns a root for them as for a transaction);
* for **withdrawals**: one point after each credit (`processWithdrawalsState`'s fold); for
  pre-merge **rewards** one point; deposit requests and access-list operations change no state and
  have none;
* a **top-level run** (`TopLevel.Run`): a refusal has none; a frame that finishes at entry (a
  precompile) has one point, its settled world; a frame that ran code has the points of its root
  (`Root.ofEntry`, exactly the root `TopLevel.Run.enteredRoot` gives): one per event of
  `Frame.Run.events` (every visit, kept or not, and every return boundary), then the root's raw
  outcome, then its settled world.

Each point carries its world, whether it is reached from the point before by an **undoing** (the
restoration of a failed frame at its return boundary, or a failed root's rollback to its
checkpoint), whether it **closes** the innermost open call (a return boundary), its visit when it
is one, the call context of the frame it lies in, whether its root's own settlement commits,
whether it is never undone (its frames and its root commit), the frames open at it, and the
accounts scheduled for deletion at it (the self-destruct sets of its frame and of every open call
site, which a frame's world does not hold). The last three let the root say "nothing is using the
manager here and nothing here will be undone" (`Point.Quiet`).

Transient storage at a point outside a top-level run is empty, as Jaune builds every top-level
world (`Transaction.prepare`, `systemInput`).
-/

namespace Blanc.V4

open Jaune

/-- The forks the manager has lived under: Cancun through BPO2 (goal I1). -/
def forks : List Fork := [.cancun, .prague, .osaka, .bpo1, .bpo2]

/-- A history of the chain under `cfg`, from `start` to `now`, every block under a covered fork.
It is Jaune's `KeptHistory`, which admits a history crossing from one fork to the next (the
fork of each block is `cfg.forkAt` of its number and timestamp, `KeptStep.forkAt`). -/
structure History where
  cfg : ChainConfig
  start : BlockChain
  blocks : List KeptBlock
  now : BlockChain
  kept : KeptHistory cfg start blocks now
  covered : ∀ b ∈ blocks, b.fork ∈ forks

/-- One point of a history. -/
structure Point where
  world : World
  /-- The index of the block whose execution the point lies in; a tip after block `i` has index
  `i + 1`, the first tip `0`. -/
  block : Nat
  tip : Bool := false
  /-- Reached from the point before by an undoing, not by a transition. -/
  restored : Bool := false
  /-- A return boundary: the caller of the innermost open call resumes here. -/
  closes : Bool := false
  visit : Option Frame.Run.Visit := none
  /-- The call context of the frame the point lies in (the resumed frame, at a return boundary);
  none outside every frame run. -/
  frame : Option CallContext := none
  /-- The path of the frame the point lies in, relative to its root (the resumed frame's, at a
  return boundary); none outside every frame run. -/
  path : Option (List Nat) := none
  /-- The point's root's own settlement commits (`Frame.settlementCommits root.frame
  root.outcome`, the test `Root.frames` and `Root.keptCalls` apply). -/
  rootCommits : Bool := false
  /-- **Never undone**: in a root's run, the frame the point lies in and every frame enclosing it
  commit (Jaune's `Visit.kept`, of the visit or, at a return boundary, of the resumed caller), and
  the root's own settlement commits; at the root's raw outcome, the root's settlement commits.
  Every point outside a root's run is never undone (a kept history's operations all stand). -/
  kept : Bool := true
  /-- The call contexts of the frames **open** at the point, innermost first: at a visit, its own
  frame's and the enclosing ones (`Visit.enclosing`); at a return boundary, the resumed caller's
  and those enclosing it. Empty outside every frame run. -/
  openFrames : List CallContext := []
  /-- The accounts **scheduled for deletion** at the point: in a root's run, the self-destruct set
  of the frame the point lies in together with each open call site's (the caller's substate at the
  call, which a child entered under a refund of zero does not inherit, `Frame.startState`); after
  the root, its settled self-destruct set until `settleSelfDestructs` erases each account. -/
  deleting : List Address := []

/-- A world with a state and empty transient storage, as Jaune builds a top-level world. -/
def stateWorld (s : State) : World := ⟨s, .empty, .emptyWithCapacity⟩

/-- The world a raw frame outcome holds; none for a fault. -/
def exitWorld? : Except Fault Frame.Exit → Option World
  | .ok (.finished _ s) => some s.world
  | .ok (.reverted _ s) => some s.world
  | .ok (.halted _ s) => some s.world
  | .error _ => none

/-- The world a raw frame outcome holds; none for a fault. -/
def exitState? : Except Fault Frame.Exit → Option Frame.State
  | .ok (.finished _ s) => some s
  | .ok (.reverted _ s) => some s
  | .ok (.halted _ s) => some s
  | .error _ => none

/-- The self-destruct set of a frame state, as a list. -/
def selfDestructsOf (s : Frame.State) : List Address := s.substate.selfDestructs.toList

/-- The point of one event of a root's run, and the stack of the open call sites' self-destruct
sets after it (innermost first). At a return boundary the world is the caller's resumed world,
reached by an undoing when the child's settlement does not commit. A fault leaves no world; that
point keeps the caller's (a fault is unreachable in a kept history: the transaction, system call
or block fails; the lemma is owed, see the sheets).

The last arm (an exit whose caller's step spawned nothing) is unreachable: `Frame.Run.eventsFrom`
emits `.exit here` only in its `callRan` and `callRanEnd` arms, where `here.node.head` is
`callRan` or `callRanEnd`. Lean's match must be total; that arm is marked never kept, so it can
never be a root, and it is named on the sheet as a lemma owed (`Frame.Run.events_exit_head`). -/
def eventPoint (b : Nat) (commits : Bool) (outer : List (List Address)) :
    Frame.Run.Event → Point × List (List Address)
  | .visit v =>
    ({ world := v.node.start.state.world, block := b, visit := some v,
       frame := some v.node.start.context, path := some v.path, rootCommits := commits,
       kept := v.kept && commits, openFrames := v.node.start.context :: v.enclosing,
       deleting := selfDestructsOf v.node.start.state ++ outer.flatten },
     match v.node.head with
     | .callRan f .. => selfDestructsOf f.checkpoint :: outer
     | .callRanEnd f .. => selfDestructsOf f.checkpoint :: outer
     | _ => outer)
  | .exit caller =>
    let outer' := outer.tail
    let opens := caller.node.start.context :: caller.enclosing
    (match caller.node.head with
     | .callRan f _ raw _ s =>
       { world := s.world, block := b, closes := true, restored := !Frame.settlementCommits f raw,
         frame := some caller.node.start.context, path := some caller.path, rootCommits := commits,
         kept := caller.kept && commits, openFrames := opens,
         deleting := selfDestructsOf s ++ outer'.flatten }
     | .callRanEnd f _ raw out =>
       { world := (exitWorld? out).getD caller.node.start.state.world, block := b, closes := true,
         restored := !Frame.settlementCommits f raw, frame := some caller.node.start.context,
         path := some caller.path, rootCommits := commits, kept := caller.kept && commits,
         openFrames := opens,
         deleting := ((exitState? out).map selfDestructsOf).getD [] ++ outer'.flatten }
     | _ =>
       { world := caller.node.start.state.world, block := b, closes := true,
         frame := some caller.node.start.context, path := some caller.path, rootCommits := commits,
         kept := false, openFrames := opens },
     outer')

/-- The points of a root's events, in order, threading the open sites' self-destruct sets. -/
def eventPoints (b : Nat) (commits : Bool) : List (List Address) → List Frame.Run.Event → List Point
  | _, [] => []
  | outer, e :: es => (eventPoint b commits outer e).1 :: eventPoints b commits (eventPoint b commits outer e).2 es

/-- The world a root's settlement leaves: the success world, or its checkpoint's on failure
(`TopLevel.Run.settlement`). -/
def settledWorld (root : Root) : World :=
  match root.settled with
  | .ok (.success _ _ _ w _ _) => w
  | _ => root.frame.checkpoint.world

/-- The self-destruct set a root's settlement hands to the transaction (`accountsToDelete`). -/
def settledDeleting (root : Root) : List Address :=
  match root.settled with
  | .ok (.success _ _ _ _ sub _) => sub.selfDestructs.toList
  | _ => []

/-- The points of a root: its events, its raw outcome, its settled world. -/
def rootPoints (b : Nat) (root : Root) : List Point :=
  let commits := Frame.settlementCommits root.frame root.outcome
  eventPoints b commits [] (Frame.Run.events root.run) ++
    [{ world := (exitWorld? root.outcome).getD root.running.state.world, block := b, kept := commits,
       deleting := ((exitState? root.outcome).map selfDestructsOf).getD [] },
     { world := settledWorld root, block := b, restored := !commits, deleting := settledDeleting root }]

/-- The world a top-level frame that finished at entry leaves. -/
def resultWorld (f : Frame) : Frame.Result → World
  | .success _ _ _ w _ _ => w
  | _ => f.checkpoint.world

/-- The points of a top-level run. -/
def topPoints (b : Nat) : TopLevel.Run → List Point
  | .refused _ => []
  | .frame f _ top =>
    { world := f.checkpoint.world, block := b } ::
      match top.root with
      | some r => rootPoints b (Root.ofEntry f r)
      | none => [{ world := resultWorld f top.result, block := b, restored := top.result.failed }]

/-- One account of `settleSelfDestructs`. -/
def selfDestructStep (rules : ForkRules) (s : State) (a : Address) : State :=
  match rules.stateGas with
  | none => destroyAccount s a
  | some _ => clearAccountPreservingBalance s a

/-- One account of `sweepTouchedAccounts`. -/
def sweepStep (rules : ForkRules) (s : State) (a : Address) : State :=
  if rules.settlement.touchedSweep then
    if accountExistsAndIsEmpty s a then destroyAccount s a else s
  else s

/-- The points of a transaction, in `Transaction.run`'s order. The settlement sub-steps are
`Transaction.settleRun`'s, computed from the run's own record. -/
def txPoints (b : Nat) (run : TransactionRun) : List Point :=
  let block := run.entry.message.context.block
  let effects := run.message.settlement run.entry
  let s1 := effects.state.addBalance run.sender
    (run.gasSettlement.gasLeft * run.effectiveGasPrice).toU256
  let s2 := s1.addBalance block.coinbase
    (run.gasSettlement.gasUsed * (run.effectiveGasPrice - block.baseFeePerGas)).toU256
  let destroyed := effects.accountsToDelete.toList.scanl (selfDestructStep block.rules) s2
  let s3 := destroyed.getLast?.getD s2
  let swept := effects.touchedAccounts.toList.scanl (sweepStep block.rules) s3
  let dels := effects.accountsToDelete.toList
  let pt (s : State) : Point := { world := stateWorld s, block := b }
  let ptD (s : State) (d : List Address) : Point := { world := stateWorld s, block := b, deleting := d }
  pt run.entry.message.context.tx.originalState :: { world := run.entry.checkpoint.world, block := b } ::
    topPoints b run.message ++ [ptD s1 dels, ptD s2 dels] ++
      (destroyed.tail.zipIdx.map fun (s, i) => ptD s (dels.drop (i + 1))) ++ swept.tail.map pt

/-- The points of a system call or request call. -/
def sysPoints (b : Nat) (sr : SystemRun) : List Point :=
  { world := sr.input.checkpoint.world, block := b } :: topPoints b sr.message

/-- The state an operation leaves, from the state it starts in. -/
def opAfter (σ : State) : BodyOperationRun → State
  | .systemCall _ _ sr => sr.settlement.state
  | .requestCall _ _ _ sr => sr.settlement.state
  | .transaction run => run.state
  | .withdrawals _ ws => processWithdrawalsState σ ws
  | .rewards cb r credits => creditAll credits (σ.addBalance cb r.toU256)
  | _ => σ

/-- One withdrawal's credit (`processWithdrawalsState`'s step). -/
def withdrawalStep (s : State) (wd : Withdrawal) : State :=
  s.addBalance wd.address (wd.amount * (10 ^ 9).toU256)

/-- The points of one operation, from the state it starts in. -/
def opPoints (b : Nat) (σ : State) : BodyOperationRun → List Point
  | .systemCall _ _ sr => sysPoints b sr
  | .requestCall _ _ _ sr => sysPoints b sr
  | .transaction run => txPoints b run
  | .withdrawals _ ws => (ws.scanl withdrawalStep σ).tail.map fun s => { world := stateWorld s, block := b }
  | op@(.rewards ..) => [{ world := stateWorld (opAfter σ op), block := b }]
  | _ => []

/-- The points of a block's operations, threading each operation's starting state. -/
def opsPoints (b : Nat) : State → List BodyOperationRun → List Point
  | _, [] => []
  | σ, op :: ops => opPoints b σ op ++ opsPoints b (opAfter σ op) ops

/-- A tip. -/
def tipPoint (b : Nat) (s : State) : Point := { world := stateWorld s, block := b, tip := true }

/-- **The points of a history**, in execution order. -/
def History.points (tr : History) : List Point :=
  tipPoint 0 tr.start.state ::
    tr.blocks.zipIdx.flatMap fun (kb, i) =>
      opsPoints i kb.parent.state kb.run.operationRuns ++ [tipPoint (i + 1) kb.post.state]

/-- A place: a position in the history's points. -/
abbrev History.Place (tr : History) := Fin tr.points.length

/-- The point at a place. -/
def History.pt (tr : History) (q : tr.Place) : Point := tr.points.get q

/-- The world at a place. -/
def History.world (tr : History) (q : tr.Place) : World := (tr.pt q).world

/-- **An observed place**: a block tip, or the entry of a kept frame (the visit opens a frame,
its kept flag is set, and its root's own settlement commits). -/
def History.Observed (tr : History) (q : tr.Place) : Prop :=
  (tr.pt q).tip = true ∨
    ∃ v, (tr.pt q).visit = some v ∧ v.frameStart = true ∧ v.kept = true ∧ (tr.pt q).rootCommits = true

/-- **The manager's account as its creation leaves it**, in a world: the deployed runtime, a
persistent storage whose only nonzero word is the owner's, at slot 0 (every one of the `2^256`
slots read), and an empty transient storage. -/
def FreshManager (w : World) : Prop :=
  w.state.getCode manager = managerCode ∧
    (∃ owner : Nat, ∀ k < 2 ^ 256, sload w k = if k = ownerSlot then owner else 0) ∧
    ∀ k < 2 ^ 256, tload w k = 0

/-- **Nothing is using the manager at a point, and nothing at it will be undone**: the point is
never undone (`Point.kept`: its frames and its root commit), no frame whose storage account is the
manager is open at it, and the manager is not scheduled for deletion at it. -/
def Point.Quiet (pt : Point) : Prop :=
  pt.kept = true ∧ (∀ ctx ∈ pt.openFrames, ctx.recipient ≠ manager) ∧ manager ∉ pt.deleting

/-- **Rooted at a place**: "the manager has just been deployed and nothing has used it yet".
The user's decision of 2026-11-28 (item F: rooted at the manager's creation, with a separate
creation lemma) with the master's repair after the review (finding A): at `p` the manager's
account is as its creation leaves it (`FreshManager`), and the point is quiet (`Point.Quiet`).
The creation lemma (not this unit) shows that the return boundary of the manager's creation frame
on mainnet is such a place. -/
def History.Rooted (tr : History) (p : tr.Place) : Prop :=
  FreshManager (tr.world p) ∧ (tr.pt p).Quiet

/-- The child a visit spawns, with what its caller resumes from, whether it ran code, and whether
its settlement commits; none when the visit's step spawns nothing. -/
structure Spawn where
  child : Frame
  result : Except Fault Frame.Result
  /-- The child finished at entry (no run of its own, no return boundary). -/
  atEntry : Bool
  committed : Bool

/-- What a visit's step spawns (`Frame.Run.Node.head`). -/
def spawnOf (v : Frame.Run.Visit) : Option Spawn :=
  match v.node.head with
  | .callDone f res _ _ => some ⟨f, res, true, false⟩
  | .callDoneEnd f res _ => some ⟨f, res, true, false⟩
  | .callRan f _ raw _ _ => some ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩
  | .callRanEnd f _ raw _ => some ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩
  | _ => none

/-- A frame runs as the manager: its storage account is the manager. -/
def InManager (ctx : CallContext) : Bool := ctx.recipient == manager

end Blanc.V4
