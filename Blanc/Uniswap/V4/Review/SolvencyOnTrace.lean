import Blanc.Uniswap.V4.Solvency

/-!
# Uniswap v4 solvency over a call trace: a third draft

A draft for the user's review, beside `SolvencyCurrent.lean` and `SolvencyProposed.lean`. Nothing
here is frozen and nothing here is proved. Written against Blanc `9e21dc644` (Jaune `eadc6fcf1`).

Unlike `SolvencyProposed.lean`, this draft is **not** meant to follow from the frozen statements:
its token premise is weaker than the frozen one, so proving it means proving the accounting again.

## The idea

A history is read as a **call trace**: the list of its *moments*, in order, where a moment is one
of four things an EVM reader already knows.

* the end of a block (and the start of the history);
* the end of an operation of a block: a transaction, a system call, the withdrawals;
* the start of a call that runs code (a message call or a contract creation, at any depth);
* the return of such a call.

Nothing finer appears: no instruction is a moment. Between two neighbouring moments exactly one
frame runs, and no other contract can look at the state in between.

Section 1 builds the trace from Jaune's records alone (it uses no `Point` and no `Visit`).
Section 2 restates the three premises over it. Section 3 has the statements.

## What a reader should check

* The shape of the statement is the frozen one's: a starting moment `d`, a later moment `q`, the
  premises, the inequality at `q`. What changed is what `d` and `q` range over.
* The token premise now compares the balance at neighbouring **moments**, where the frozen one
  compares it at every executed instruction. A fall and a matching rise inside one stretch of one
  frame are no longer seen.
* The hash premise no longer has a stretch: it is asked of everything the manager hashed in the
  history.
-/

namespace Blanc.Chain

open Jaune

/-! ## 1. The call trace -/

/-- The four kinds of moment. -/
inductive Moment.Kind where
  /-- The end of a block; also the start of the history. -/
  | blockEnd
  /-- The end of a transaction, of a system call, or of a block's withdrawals. -/
  | operationEnd
  /-- A call that runs code starts: the state is as its first instruction finds it. -/
  | callStart
  /-- That call has returned: the state is as its caller finds it, after the rollback if the call
  failed. For a transaction's own top-level call, the state is as the transaction's settlement
  finds it. -/
  | callReturn
deriving DecidableEq

/-- **One moment of a call trace.** -/
structure Moment where
  kind : Moment.Kind
  /-- The world at the moment: accounts, and transient storage. -/
  world : World
  /-- The index of the block the moment lies in; the end of block `i` has index `i + 1`, the start
  of the history `0`. -/
  block : Nat
  /-- **Never reverted**: every call in progress at the moment, and its transaction, succeed.
  Outside every call it is true. -/
  committed : Bool := true
  /-- The moment is reached from the one before by a rollback: a failed call's return. -/
  rolledBack : Bool := false
  /-- The call contexts of the calls in progress at the moment, innermost first. At a call's
  start it is included; at its return it no longer is. -/
  inProgress : List CallContext := []
  /-- The accounts scheduled for deletion at the moment (`SELFDESTRUCT` takes effect when the
  transaction ends). -/
  deleting : List Address := []
  /-- At a call's start and at its return: the call context of the frame that made the call; none
  for a transaction's own top-level call. -/
  caller : Option CallContext := none
  /-- At a call's start and at its return: the call, with its result and whether its effects
  stand. -/
  call : Option Spawn := none

/-- The moments inside one frame's run, in order: for each call the frame makes that runs code,
its start, the moments inside it, and its return. `kept` says the frame and everything enclosing
it succeed; `inProgress` are the calls in progress, this frame's included; `outer` are the
self-destruct sets of the enclosing call sites. -/
def callMoments (b : Nat) {r e} (t : Frame.Run r e) (kept : Bool) (inProgress : List CallContext)
    (outer : List (List Address)) : List Moment :=
  match t with
  | .stop _ | .halt _ | .callDoneEnd .. => []
  | .next _ rest => callMoments b rest kept inProgress outer
  | .callDone _ _ _ rest => callMoments b rest kept inProgress outer
  | .callRan (child := f) (cr := cr) (raw := raw) (state := s) _ _ child _ rest =>
    let commits := Frame.settlementCommits f raw
    let sp : Spawn := ⟨f, raw >>= settle f, false, commits⟩
    let outer' := selfDestructsOf f.checkpoint :: outer
    { kind := .callStart, world := cr.state.world, block := b, committed := kept && commits,
      inProgress := cr.context :: inProgress,
      deleting := selfDestructsOf cr.state ++ outer'.flatten,
      caller := some r.context, call := some sp } ::
      (callMoments b child (kept && commits) (cr.context :: inProgress) outer' ++
        { kind := .callReturn, world := s.world, block := b, committed := kept,
          rolledBack := !commits, inProgress := inProgress,
          deleting := selfDestructsOf s ++ outer.flatten,
          caller := some r.context, call := some sp } ::
          callMoments b rest kept inProgress outer)
  | .callRanEnd (child := f) (cr := cr) (raw := raw) (out := out) _ _ child _ =>
    let commits := Frame.settlementCommits f raw
    let sp : Spawn := ⟨f, raw >>= settle f, false, commits⟩
    let outer' := selfDestructsOf f.checkpoint :: outer
    { kind := .callStart, world := cr.state.world, block := b, committed := kept && commits,
      inProgress := cr.context :: inProgress,
      deleting := selfDestructsOf cr.state ++ outer'.flatten,
      caller := some r.context, call := some sp } ::
      (callMoments b child (kept && commits) (cr.context :: inProgress) outer' ++
        [{ kind := .callReturn, world := (exitWorld? out).getD r.state.world, block := b,
           committed := kept, rolledBack := !commits, inProgress := inProgress,
           deleting := ((exitState? out).map selfDestructsOf).getD [] ++ outer.flatten,
           caller := some r.context, call := some sp }])
termination_by sizeOf t

/-- The moments of a top-level call that runs code: its start, the moments inside it, and its
return, at which the world is the one its settlement leaves. -/
def rootMoments (b : Nat) (root : Root) : List Moment :=
  let commits := Frame.settlementCommits root.frame root.outcome
  let sp : Spawn := ⟨root.frame, root.settled, false, commits⟩
  { kind := .callStart, world := root.running.state.world, block := b, committed := commits,
    inProgress := [root.running.context], deleting := selfDestructsOf root.running.state,
    call := some sp } ::
    (callMoments b root.run commits [root.running.context] [] ++
      [{ kind := .callReturn, world := settledWorld root, block := b, rolledBack := !commits,
         deleting := settledDeleting root, call := some sp }])

/-- The top-level call of an operation, when it has one. -/
def Body.OperationResult.topLevel? : Body.OperationResult → Option TopLevel.Result
  | .systemCall _ _ sr => some sr.message
  | .requestCall _ _ _ sr => some sr.message
  | .transaction run => some run.message
  | _ => none

/-- The moments of one operation of a block, from the state it starts in: those of its top-level
call if it runs code, then the operation's end. -/
def operationMoments (b : Nat) (σ : State) (op : Body.OperationResult) : List Moment :=
  (match Body.OperationResult.topLevel? op with
    | some (.frame f _ top) =>
      match top.root with
      | some r => rootMoments b (Root.ofEntry f r)
      | none => []
    | _ => []) ++
    [{ kind := .operationEnd, world := stateWorld (opAfter σ op), block := b }]

/-- The moments of a block's operations, threading the state each one starts in. -/
def operationsMoments (b : Nat) : State → List Body.OperationResult → List Moment
  | _, [] => []
  | σ, op :: ops => operationMoments b σ op ++ operationsMoments b (opAfter σ op) ops

end Blanc.Chain

namespace Jaune

open Blanc.Chain

/-- **The call trace of a history**: its moments, in order. -/
def History.trace (hist : History) : List Moment :=
  { kind := .blockEnd, world := stateWorld hist.start.state, block := 0 } ::
    hist.runs.zipIdx.flatMap fun (r, i) =>
      operationsMoments i r.parent.state r.body.operationResults ++
        [{ kind := .blockEnd, world := stateWorld r.post.state, block := i + 1 }]

end Jaune

namespace Blanc.Chain

open Jaune

/-! ## 2. The premises, over the trace -/

/-- **A moment at which someone can look, and what they see stands**: the end of a block, the end
of an operation, or the start of a call, never reverted. -/
def Moment.Observable (m : Moment) : Prop :=
  m.committed = true ∧ (m.kind = .blockEnd ∨ m.kind = .operationEnd ∨ m.kind = .callStart)

/-- **The account at `a` has just been deployed and nothing has used it yet**, at a moment: its
code is `code`, its storage has the shape its creation leaves, its transient storage is empty; the
moment is never reverted; no call running as `a` is in progress; and `a` is not scheduled for
deletion. -/
def Moment.JustDeployed (a : Address) (code : ByteArray) (store : Nat → Nat → Prop) (m : Moment) :
    Prop :=
  Fresh a code store m.world ∧ m.committed = true ∧
    (∀ ctx ∈ m.inProgress, ctx.recipient ≠ a) ∧ a ∉ m.deleting

/-! ### The token premise -/

/-- The state of the walk along a trace that tracks the transfers in progress: the position, the
world of the moment before, the calls in progress with what each transfer may still take, and the
call that returned at the last moment. -/
structure TraceScan where
  pos : Nat := 0
  prev : Option World := none
  stack : List Open := []
  returned : Option Open := none

/-- Arriving at a moment: a fall of the holder's balance since the moment before is charged to the
innermost transfer in progress (not across a rollback); a call that starts is pushed, with an
allowance equal to its amount when it is a `transfer` of the token by the holder; a call that
returns is popped, and a rollback restores the allowances to what they were when it started. -/
def TraceScan.arrive (holder tok : Address) (bal : World → Nat) (start : Nat) (s : TraceScan)
    (m : Moment) : TraceScan :=
  let st := match s.prev with
    | some w =>
      if m.rolledBack = false ∧ start < s.pos ∧ bal m.world < bal w then
        charge (bal w - bal m.world) s.stack
      else s.stack
    | none => s.stack
  match m.kind, m.call with
  | .callStart, some sp =>
    let allow := match m.caller with
      | some ctx => if start ≤ s.pos then transferAmount? holder tok ctx sp else none
      | none => none
    { pos := s.pos + 1, prev := some m.world,
      stack := { site := s.pos, siteCtx := m.caller.getD sp.child.message.context, sp, allow,
                 snapshot := allows st } :: st }
  | .callReturn, _ =>
    match st with
    | e :: es =>
      { pos := s.pos + 1, prev := some m.world,
        stack := if m.rolledBack then restoreAllows e.snapshot es else es, returned := some e }
    | [] => { pos := s.pos + 1, prev := some m.world }
  | _, _ => { pos := s.pos + 1, prev := some m.world, stack := st }

/-- The premise at the arrival at one moment. (1) **Every fall is charged**: if the holder's
balance is lower than at the moment before, and this is not a rollback, a transfer by the holder
is in progress and the fall is at most what the innermost one may still take. (2) **Each answer is
true**: a `balanceOf(holder)` call by the holder that returns here, and whose reply is decoded,
returns the holder's balance in the world the call started in. -/
def HonestAtMoment (holder : Address) (c : Token) (start : Nat) (s : TraceScan) (m : Moment) :
    Prop :=
  let bal := fun w => c.balance w holder
  (∀ w, s.prev = some w → m.rolledBack = false → bal m.world < bal w →
      ∃ a, innermostAllow s.stack = some a ∧ bal w - bal m.world ≤ a) ∧
  (∀ e ctx sp, (s.arrive holder c.addr bal start m).returned = some e → start ≤ e.site →
      m.caller = some ctx → m.call = some sp → IsBalanceQuery holder c.addr ctx sp →
      ∀ x, decodedWord? sp.result = some x → x = bal sp.child.enteredWorld)

/-- **The token premise for a holder**, over the moments after position `d` up to position `q` of
a trace: the holder's balance goes down only while the holder itself is sending a `transfer`, by
no more in total than the transfer's amount; and each `balanceOf` it asks about itself is answered
truly. -/
def Token.HonestOnTrace (holder : Address) (c : Token) (moments : List Moment) (d q : Nat) :
    Prop :=
  ∀ j, d < j → j ≤ q → ∀ m, moments[j]? = some m →
    HonestAtMoment holder c d
      ((moments.take j).foldl (TraceScan.arrive holder c.addr (fun w => c.balance w holder) d) {})
      m

/-! ### The hash premise -/

/-- The byte string a `KECCAK256` instruction hashes, when the next instruction is one. -/
def keccakInput? (r : Frame.Running) : Option Bytes :=
  match r.getOp, r.state.machine.stack with
  | some (.next (.plain .keccak256)), off :: size :: _ =>
    some (r.state.machine.memory.read off.toNat size.toNat).1
  | _, _ => none

/-- What one call hashed with its own instructions (its callees' hashes are theirs). -/
def callHashed (n : Frame.Run.Node) : List Bytes :=
  (Frame.Run.spine n.run).filterMap fun k => keccakInput? k.start

end Blanc.Chain

namespace Jaune

open Blanc.Chain

/-- **Everything the calls running as `a` hashed in a history**, reverted calls included. -/
def History.hashedBy (hist : History) (a : Address) : List Bytes :=
  hist.roots.flatMap fun root =>
    (root.run.frames.filter fun n => RunsAs a n.start.context).flatMap callHashed

/-- **The ether premise**, from block `b` on: in every such block, the ether in existence when
the block starts, plus the validator withdrawals it pays, is below `2^256` wei. -/
def History.EtherFitsFrom (hist : History) (b : Nat) : Prop :=
  ∀ (i : Nat) (_h : i < hist.runs.length), b ≤ i →
    totalEther (hist.runs[i].parent.state) + withdrawalTotal hist.runs[i].block.withdrawals < 2 ^ 256

end Jaune

namespace Blanc.Chain

open Jaune

/-- **The storage words of a list of hash preimages are pairwise distinct**, at every record
offset, and none is one of the contract's plain slots `0` to `fixed − 1`. -/
def SlotsDistinct (preimages : List Bytes) (fixed : Nat) : Prop :=
  (∀ x ∈ preimages, ∀ y ∈ preimages, ∀ i ∈ slotOffsets, ∀ j ∈ slotOffsets,
      hashSlot x i = hashSlot y j → x = y ∧ i = j) ∧
    ∀ x ∈ preimages, ∀ i ∈ slotOffsets, ∀ n < fixed, hashSlot x i ≠ n

end Blanc.Chain

namespace Blanc.V4.TraceReview

open Jaune Blanc.Chain Blanc.V4

/-! ## 3. The statements -/

/-- **The manager has just been deployed** at a moment: its code is the deployed runtime, its
storage holds the owner alone, and nothing has used it yet. -/
def ManagerDeployed (m : Moment) : Prop := m.JustDeployed manager managerCode OwnerOnly

/-- **The token premise for the manager**, from moment `d` to moment `q` of a history's trace. -/
def TokenHonest (c : Token) (hist : History) (d q : Fin hist.trace.length) : Prop :=
  Token.HonestOnTrace manager c hist.trace d.val q.val

/-- **The hash premise for the manager**: the storage slots of the chosen holders' and positions'
entries do not collide with one another, with any slot the manager computed by hashing in the
history, or with the manager's fixed slots. -/
def NoSlotCollision (hist : History) (currency : Address) (holders : Finset Address)
    (positions : Finset Pos) : Prop :=
  SlotsDistinct
    (hist.hashedBy manager ++ (listedPre currency holders positions).toList ++ constantPres)
    plainSlots

/-- **Solvent in a token**, in a world: the manager's balance of the token covers what it owes the
chosen holders and positions in that token. -/
def Solvent (c : Token) (w : World) (holders : Finset Address) (positions : Finset Pos) : Prop :=
  obligations w c.addr holders positions ≤ c.balance w manager

/-- **Solvent in native ether**, in a world. -/
def SolventInEther (w : World) (holders : Finset Address) (positions : Finset Pos) : Prop :=
  obligations w 0 holders positions ≤ etherBalance w

/-- **v4 solvency over the call trace** (token). For every history (Cancun through BPO2), every
token, every moment `d` at which the manager has just been deployed, and every later moment `q`
that is the end of a block, the end of a transaction or the start of a call, never reverted, at
which the manager is locked: if the token premise holds from `d` to `q`, then for any holders and
positions whose slots do not collide, the manager is solvent in the token at `q`.

At the end of a block or of a transaction the manager is always locked, because transient storage
is empty there. -/
def v4_solvent_on_trace : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (c : Token) (d q : Fin hist.trace.length),
    ManagerDeployed hist.trace[d] → d ≤ q →
    hist.trace[q].Observable → Locked hist.trace[q].world →
    TokenHonest c hist d q →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      NoSlotCollision hist c.addr holders positions →
      Solvent c hist.trace[q].world holders positions

/-- **v4 solvency over the call trace** (native ether): the same, with the ether premise from the
deployment's block on in place of the token premise. -/
def v4_solvent_ether_on_trace : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (d q : Fin hist.trace.length),
    ManagerDeployed hist.trace[d] → d ≤ q →
    hist.trace[q].Observable → Locked hist.trace[q].world →
    hist.EtherFitsFrom hist.trace[d].block →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      NoSlotCollision hist 0 holders positions →
      SolventInEther hist.trace[q].world holders positions

end Blanc.V4.TraceReview
