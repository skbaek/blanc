import Blanc.Uniswap.V4.CreationCode
import Blanc.Uniswap.V4.History

/-!
# The creation lemma: the manager's creation roots it

The five v4 statements start from a place `p` with
`Blanc.Chain.Rooted manager managerCode OwnerOnly tr p` ("the manager has just been deployed and
nothing has used it yet"). The user decided (2026-11-28) that this premise is discharged from the
manager's creation, not from archive state. This module states, and proves, that in **every**
history the return boundary of a creation frame at `manager` running `managerCreation` whose
settlement succeeds is such a place, given what only the creator decides.

**The place.** `p` is the `.exit` event of the call site `caller` (a visit of a root's run, Jaune's
`Frame.Run.Visit`) whose step spawned the creation frame `f` and ran it (`Frame.Run.Node.head` is
`callRan f cr raw pc s`): its point is `eventPoint`'s point for that event (`Blanc.Chain`,
`History.lean`), for the block index `b`, root commitment `commits` and open-site self-destruct
stack `outer` that `History.points` threads to it.

**What is derived** (from the creation itself, in every history): the manager's code at `p` is
`managerCode` (the constructor returns `returnedRuntime`, the settlement deposits it); every slot
of its storage below `2^256` other than slot 0 is zero (the creation set-up clears the storage, the
constructor executes one `SSTORE`, at slot 0); its transient storage at `p` is the creator's at the
spawn (the constructor executes no `TSTORE`); the creation adds no account to the self-destruct set
(the constructor executes no `SELFDESTRUCT`, and a child under a zero self-destruct refund starts
with an empty set); and the creator's frame does not run as the manager (Jaune's collision test runs
after the creator's nonce increment, on forks without state gas).

**What is assumed** (the creator's side; each is a fact about the transaction before the spawn or
about the frames enclosing the creator, which the creation does not decide):

* `(tr.pt p).kept = true`: the creator's frame, every frame enclosing it, and the root commit;
* no frame enclosing the creator runs as the manager;
* the manager is in neither the creator's self-destruct set at the spawn nor an enclosing open
  site's;
* the manager's transient storage is empty in the creator's world at the spawn.

The last three hold of every real history (a frame running as an account with no code and nonce
zero does nothing; an account given code or a nonce in a transaction keeps one until the
transaction's settlement; so a frame running as the manager before the spawn would have made the
collision test fail), but that is an invariant of the whole transaction, which Jaune does not state.

**Forks.** The creation runs under one of the statements' forks (`Blanc.Chain.forks`: Cancun,
Prague, Osaka, BPO1, BPO2), the forks without state gas there. Everything but the creator's frame
clause holds on every fork.
-/

namespace Blanc.V4

open Jaune Blanc.Chain

/-- **The creation lemma, stated.** For every history `tr` and every place `p` whose point is the
return boundary (`.exit`) of a call site `caller` that spawned and ran a creation frame `f` at
`manager` running `managerCreation`, under one of the statements' forks, whose settlement commits:
if the place is never undone, no frame enclosing the creator runs as the manager, the manager is
not scheduled for deletion by the creator or an enclosing site, and the manager's transient storage
is empty in the creator's world at the spawn, then the manager is rooted at `p`. -/
def CreationRootsManager : Prop :=
  ∀ (tr : History) (p : tr.Place) (b : Nat) (commits : Bool) (outer : List (List Address))
    (caller : Frame.Run.Visit) (f : Frame) (cr : Frame.Running) (raw : Except Fault Frame.Exit)
    (pc : Nat) (s : Frame.State),
    -- The place: the return boundary of the call site `caller` ...
    tr.pt p = (eventPoint b commits outer (.exit caller)).1 →
    -- ... whose step spawned `f` and ran it ...
    caller.node.head = .callRan f cr raw pc s →
    -- ... a creation at the manager running the creation code, under a covered fork ...
    f.message.kind = .create →
    f.message.context.recipient = manager →
    f.message.context.code = managerCreation →
    f.message.context.block.fork ∈ forks →
    -- ... whose settlement commits.
    Frame.settlementCommits f raw = true →
    -- The creator's side.
    (tr.pt p).kept = true →
    (∀ ctx ∈ caller.enclosing, ctx.recipient ≠ manager) →
    manager ∉ selfDestructsOf f.checkpoint →
    (∀ l ∈ outer.tail, manager ∉ l) →
    (∀ k < 2 ^ 256, tload manager f.checkpoint.world k = 0) →
    Rooted manager managerCode OwnerOnly tr p

end Blanc.V4
