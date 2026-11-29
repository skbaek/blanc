import Blanc.Uniswap.V4.CreationCode
import Blanc.Uniswap.V4.History
import Blanc.Uniswap.V4.CreationWalk
import Blanc.Lift.CreationSettle
import Blanc.Lift.CreationCollision

/-!
# The creation lemma: the manager's creation roots it

The five v4 statements start from a place `p` with
`Blanc.Chain.Rooted manager managerCode OwnerOnly hist p` ("the manager has just been deployed and
nothing has used it yet"). The user decided (2026-11-28) that this premise is discharged from the
manager's creation, not from archive state. This module states, and proves, that in **every**
history the return boundary of a creation frame at `manager` running `managerCreation` whose
settlement succeeds is such a place, given one hypothesis the creator decides and three that
follow from an unproved transaction-wide invariant (below).

**The place.** `p` is the `.exit` event of the call site `caller` (a visit of a root's run, Jaune's
`Frame.Run.Visit`) whose step spawned the creation frame `f` and ran it (`Frame.Run.Node.head` is
`callRan f cr raw pc s`): its point is `eventPoint`'s point for that event (`Blanc.Chain`,
`History.lean`), for the block index `b`, root commitment `commits` and open-site self-destruct
stack `outer` that `History.points` threads to it.

**What is derived** (from the creation itself, in every history): the manager's code at `p` is
`managerCode` (the constructor returns `returnedRuntime`, the settlement deposits it); every slot
of its storage below `2^256` other than slot 0 is zero (the creation set-up clears the storage, and
the constructor's run, walked abstractly, leaves every slot but slot 0 of its account zero); its
transient storage at `p` is the creator's at the spawn (the constructor's run leaves transient
storage unchanged); the creation adds no account to the self-destruct set (the constructor's run
leaves the set unchanged, and a child starts with an empty set or the creator's); and the creator's
frame does not run as the manager (Jaune's collision test runs after the creator's nonce increment,
on forks without state gas). Slot 0's content is not characterised: the walk treats the stored
word as unknown, so the owner word is unproved here (`mainnetOwner` is tied to the creation code's
argument by a `#guard` only); `OwnerOnly` needs no more.

**What is assumed.** One hypothesis is genuinely the creator's:

* `(hist.pt p).kept = true`: the creator's frame, every frame enclosing it, and the root commit.

Three hold in every history and are consequences of a transaction-wide invariant nobody has
proved (on these forks an account with code or a nonzero nonce keeps one until the transaction
settles, and a frame running as an account with neither spawns nothing; so a frame running as the
manager before the spawn would have made the collision test fail):

* no frame enclosing the creator runs as the manager;
* the manager is in neither the creator's self-destruct set at the spawn nor an enclosing open
  site's;
* the manager's transient storage is empty in the creator's world at the spawn.

On mainnet they are immediate once the creator is the transaction's root frame.

**Forks.** The creation runs under one of the statements' forks (`Blanc.Chain.forks`: Cancun,
Prague, Osaka, BPO1, BPO2), the forks without state gas there. Everything but the creator's frame
clause holds on every fork, and that clause needs only that the call site runs on a fork without
state gas (`creation_roots_manager_of_noStateGas`). At an actual call site of a history that holds
without any fork hypothesis (`Blanc.V4.creation_roots_manager_of_visit`, `Instance.lean`, from
`History.visit_noStateGas`), so the fork tie the first sheet listed as owed is not needed.

**Lemma owed** (not proved here): the transaction-wide invariant above (Jaune, beside
`State.Protected` in `AccountWriteFacts.lean`, over a transaction's run).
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
  ∀ (hist : History) (p : hist.Place) (b : Nat) (commits : Bool) (outer : List (List Address))
    (caller : Frame.Run.Visit) (f : Frame) (cr : Frame.Running) (raw : Except Fault Frame.Exit)
    (pc : Nat) (s : Frame.State),
    -- The place: the return boundary of the call site `caller` ...
    hist.pt p = (eventPoint b commits outer (.exit caller)).1 →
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
    (hist.pt p).kept = true →
    (∀ ctx ∈ caller.enclosing, ctx.recipient ≠ manager) →
    manager ∉ selfDestructsOf f.checkpoint →
    (∀ l ∈ outer.tail, manager ∉ l) →
    (∀ k < 2 ^ 256, tload manager f.checkpoint.world k = 0) →
    Rooted manager managerCode OwnerOnly hist p

open Blanc.Lift Blanc.Lift.Abs in
/-- **The creation lemma, on any fork without state gas at the call site.** The statements' forks
(`creation_roots_manager`) are one way to meet the fork clause; an actual call site of a history
is another (`Blanc.V4.creation_roots_manager_of_visit`, `Instance.lean`). -/
theorem creation_roots_manager_of_noStateGas (hist : History) (p : hist.Place) (b : Nat)
    (commits : Bool) (outer : List (List Address)) (caller : Frame.Run.Visit) (f : Frame)
    (cr : Frame.Running) (raw : Except Fault Frame.Exit) (pc : Nat) (s : Frame.State)
    (hpt : hist.pt p = (eventPoint b commits outer (.exit caller)).1)
    (hhead : caller.node.head = .callRan f cr raw pc s)
    (hk : f.message.kind = .create) (hrec : f.message.context.recipient = manager)
    (hcode : f.message.context.code = managerCreation)
    (hsg : caller.node.start.context.block.rules.stateGas = none)
    (hcommit : Frame.settlementCommits f raw = true) (hkept : (hist.pt p).kept = true)
    (hencl : ∀ ctx ∈ caller.enclosing, ctx.recipient ≠ manager)
    (hdel : manager ∉ selfDestructsOf f.checkpoint) (hdelout : ∀ l ∈ outer.tail, manager ∉ l)
    (htr : ∀ k < 2 ^ 256, tload manager f.checkpoint.world k = 0) :
    Rooted manager managerCode OwnerOnly hist p := by
  obtain ⟨pending, hstep, henter, ⟨child⟩, hres⟩ := CreationSettle.head_callRan hhead
  obtain ⟨hw, -, hopen, hdelEq⟩ :=
    CreationSettle.eventPoint_exit_callRan (b := b) (commits := commits) (outer := outer) hhead
  -- The raw outcome finished, and settled successfully.
  obtain ⟨out', g, m, w, sub, trl, hsettle⟩ := Frame.settlementCommits_iff.mp hcommit
  have hfin := Frame.finished_of_settlementCommits hcommit
  rcases raw with fault | ⟨out, s1⟩ | ⟨out, s1⟩ | ⟨reason, s1⟩
  · cases hfin
  swap
  · cases hfin
  swap
  · cases hfin
  have hset : settle f (.finished out s1) = .ok (.success out' g m w sub trl) := hsettle
  obtain ⟨rfl, hwstate, hwtr, hsubsd⟩ := CreationSettle.settle_create_success hk hset
  obtain ⟨v, hv, hresume⟩ := resumeCaller_ok hres
  rw [hsettle] at hv
  cases hv
  obtain ⟨hsw, hssd⟩ := CreationSettle.resume_success hresume
  -- The constructor's run, lifted and walked abstractly.
  obtain ⟨hpc, hctx, hst0, hmem0, htr0, hz0, hsd0⟩ := CreationSettle.enter_create hk henter
  obtain ⟨f0, hf0, hrunP⟩ := Blanc.Lift.UniswapV4.PoolManagerCreation.lift
    (by rw [hctx, hcode]; rfl) hpc (show Stops (.finished _ _) from trivial) child
  have hf0' : f0 = Blanc.Lift.UniswapV4.PoolManagerCreation.t_0000_c0 := (Option.some.inj hf0).symm
  subst hf0'
  have henv : EnvOk creationEnv cr.context :=
    ⟨by rw [hctx, hrec]; rfl, (fun _ hv => by cases hv), (by rw [hctx, hcode]; rfl),
      (by rw [hctx, hcode, managerCreation_size]; rfl)⟩
  have hrel : Rel creationEnv cr.state.world.transientStorage cr.state.substate.selfDestructs
      ⟨[], []⟩ cr.state :=
    ⟨by rw [hst0]; exact List.Forall₂.nil, fun k => hmem0 k,
      ⟨rfl, rfl, by
        show ZeroBut0 (cr.state.world.state.get manager)
        rw [← hrec]; exact hz0⟩⟩
  obtain ⟨o, ho, hmatch⟩ := absRun_sound henv (fun h => h) hrunP _ rfl 200 _ _ hrel creation_absRun
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  swap
  · exact absurd rfl (hmatch _ s1)
  swap
  · exact absurd rfl (hmatch _ s1)
  obtain ⟨hout, hinv⟩ := hmatch _ s1 rfl
  rw [creation_window] at hout
  subst hout
  -- The world at `p`.
  have hworld : hist.world p = w := by
    show (hist.pt p).world = w
    rw [hpt, hw, hsw]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- code
    rw [hworld]
    rw [hwstate, hrec, CreationSettle.getCode_setCode_self, managerCode_eq_returned]
    show returnedRuntime.length ≠ 0
    unfold returnedRuntime
    rw [List.length_append, List.length_append, show (addrWord manager).length = 32 from U256.length_toBytes _]
    omega
  · -- storage: the owner alone
    intro k hk
    rw [hworld]
    by_cases hk0 : k = ownerSlot
    · exact Or.inl hk0
    · refine Or.inr ?_
      have hz : ZeroBut0 (w.state.get manager) := by
        rw [hwstate, hrec]
        exact CreationSettle.zeroBut0_setCode hinv.storage
      have hne : k.toU256 ≠ 0 := by
        intro h0
        apply hk0
        have h1 := U256.toNat_toU256_of_lt hk
        rw [h0] at h1
        exact h1.symm
      unfold sload
      rw [hz _ hne]
      rfl
  · -- transient storage: the creator's at the spawn
    intro k hk
    rw [hworld]
    unfold tload
    rw [hwtr, hinv.transient, htr0]
    exact htr k hk
  · -- kept
    exact hkept
  · -- no open frame runs as the manager
    rw [hpt, hopen]
    intro ctx hctx'
    rcases List.mem_cons.mp hctx' with rfl | hin
    · rw [← hrec]
      exact CreationCollision.step_create_not_self hstep hk hsg
    · exact hencl ctx hin
  · -- not scheduled for deletion
    rw [hpt, hdelEq]
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · have h1' : manager ∈ s.substate.selfDestructs := Std.HashSet.mem_toList.mp h1
      rw [hssd] at h1'
      have hc : (f.checkpoint.substate.selfDestructs ∪ sub.selfDestructs).contains manager :=
        Std.HashSet.mem_iff_contains.mp h1'
      rcases Std.HashSet.mem_union_iff.mp hc with hc1 | hc2
      · exact hdel (Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr hc1))
      · have hcr : manager ∈ cr.state.substate.selfDestructs := by
          rw [← hinv.selfDestructs, ← hsubsd]
          exact Std.HashSet.mem_iff_contains.mpr hc2
        exact hdel (Std.HashSet.mem_toList.mpr (hsd0 _ hcr))
    · obtain ⟨l, hl, hml⟩ := List.mem_flatten.mp h2
      exact hdelout l hl hml

/-- **The creation lemma.** -/
theorem creation_roots_manager : CreationRootsManager := by
  intro hist p b commits outer caller f cr raw pc s hpt hhead hk hrec hcode hfork hcommit hkept hencl
    hdel hdelout htr
  obtain ⟨_, hstep, -⟩ := Blanc.Lift.CreationSettle.head_callRan hhead
  obtain ⟨_, hx⟩ := step_spawn_message hstep
  have hsg : caller.node.start.context.block.rules.stateGas = none := by
    rw [← (MessageOp.step_spawn_context hx).1]
    exact Blanc.Lift.CreationSettle.stateGas_none_of_forks hfork
  exact creation_roots_manager_of_noStateGas hist p b commits outer caller f cr raw pc s hpt hhead hk
    hrec hcode hsg hcommit hkept hencl hdel hdelout htr

end Blanc.V4
