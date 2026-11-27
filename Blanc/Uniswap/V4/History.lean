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
is one, the call context of the frame it lies in, and whether its root's own settlement commits.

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

/-- A world with a state and empty transient storage, as Jaune builds a top-level world. -/
def stateWorld (s : State) : World := ⟨s, .empty, .emptyWithCapacity⟩

/-- The world a raw frame outcome holds; none for a fault. -/
def exitWorld? : Except Fault Frame.Exit → Option World
  | .ok (.finished _ s) => some s.world
  | .ok (.reverted _ s) => some s.world
  | .ok (.halted _ s) => some s.world
  | .error _ => none

/-- The point of one event of a root's run. At a return boundary the world is the caller's
resumed world, reached by an undoing when the child's settlement does not commit. A fault leaves
no world; that point keeps the caller's (a fault is unreachable in a kept history: the
transaction, system call or block fails; the lemma is owed, see the sheets). -/
def eventPoint (b : Nat) (commits : Bool) : Frame.Run.Event → Point
  | .visit v =>
    { world := v.node.start.state.world, block := b, visit := some v,
      frame := some v.node.start.context, path := some v.path, rootCommits := commits }
  | .exit caller =>
    match caller.node.head with
    | .callRan f _ raw _ s =>
      { world := s.world, block := b, closes := true, restored := !Frame.settlementCommits f raw,
        frame := some caller.node.start.context, path := some caller.path, rootCommits := commits }
    | .callRanEnd f _ raw out =>
      { world := (exitWorld? out).getD caller.node.start.state.world, block := b, closes := true,
        restored := !Frame.settlementCommits f raw, frame := some caller.node.start.context,
        path := some caller.path, rootCommits := commits }
    | _ =>
      { world := caller.node.start.state.world, block := b, closes := true,
        frame := some caller.node.start.context, path := some caller.path, rootCommits := commits }

/-- The world a root's settlement leaves: the success world, or its checkpoint's on failure
(`TopLevel.Run.settlement`). -/
def settledWorld (root : Root) : World :=
  match root.settled with
  | .ok (.success _ _ _ w _ _) => w
  | _ => root.frame.checkpoint.world

/-- The points of a root: its events, its raw outcome, its settled world. -/
def rootPoints (b : Nat) (root : Root) : List Point :=
  let commits := Frame.settlementCommits root.frame root.outcome
  (Frame.Run.events root.run).map (eventPoint b commits) ++
    [{ world := (exitWorld? root.outcome).getD root.running.state.world, block := b },
     { world := settledWorld root, block := b, restored := !commits }]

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
  let pt (s : State) : Point := { world := stateWorld s, block := b }
  pt run.entry.message.context.tx.originalState :: { world := run.entry.checkpoint.world, block := b } ::
    topPoints b run.message ++ ([s1, s2] ++ destroyed.tail ++ swept.tail).map pt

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

/-- **Rooted at a place** (the user's decision of 2026-11-28, item F): at `p` the manager's
account holds the deployed runtime, its persistent storage holds one word, the owner, at slot 0,
and its transient storage is empty. The creation lemma (not this unit) shows the manager's creation
ends in such a place. -/
def History.Rooted (tr : History) (p : tr.Place) : Prop :=
  (tr.world p).state.getCode manager = managerCode ∧
    (∃ owner : Nat, ∀ k, sload (tr.world p) k = if k = ownerSlot then owner else 0) ∧
    ∀ k, tload (tr.world p) k = 0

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
