import Blanc.Uniswap.V4.Proof.ConductGivesKept
import Blanc.Uniswap.V4.Proof.AsAskedSuccess
import Blanc.Uniswap.V4.Headline.Conduct

/-!
# From a call of a block to the frame it ran (WP1: H1, H2, H4)

Goal `blanc-uniswap-line-v1`, WP1 of the additions/removals proof plan (§2, H1, H2, H4).

* **H1, item to frame** (`reachCarry`, `reachRootRule`, `call_reached`): every call among what a
  block after the reading did and kept, that ran code and succeeded, ran a frame `G` of the block's
  scope (`ReachedFrame`): `G` starts in the call's start world with the call's context, what the
  call lists inside it is what `G` did, `G`'s exit returns the two contracts' books to the world the
  caller resumed in, and the call is either a call `c` on the spine of a frame of the scope with
  `c.childNode = G` or a recorded root with `rootNode root = G`. The carry is a `SpineCarry` with
  `Frm = ScopeFrame (blockDid blk)`, a trivial invariant, and the observation `ReachSeen`.
* **H2, request frame finished**: `ReachedFrame.finished`, from the call's success.
* **H4, the unlocking entry** (`request_reached`): a call carrying the plain request
  `actionsRequest (.unlocking deadline) acts` ran a position-manager frame of the scope whose
  `unlock` call (if it succeeded, `UnlockSucceeds`) is a call that ran a manager frame with
  `unlockRequest acts`, within which the `unlockCallback` call ran a finished position-manager
  frame with `callbackRequest acts` (`unlockHop`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## 1. The frame a call ran -/

/-- **The frame `G` that a kept call ran**, in the scope of `L`: what H1 hands on. -/
structure ReachedFrame (L : List Item) (made : Call) (inside : List Item) (after : World)
    (G : Frame.Run.Node) : Prop where
  scope : ScopeFrame L G
  finished : Frame.rawFinished G.exit = true
  start : made.start = G.start.state.world
  context : made.message.context = G.start.context
  insideEq : inside = did G.run
  returns : ∃ e, G.exit = .ok e ∧ SameBooks e.state.world after
  via : (∃ (F : Frame.Run.Node) (i : Nat) (c : RanAt F i), ScopeFrame L F ∧ c.childNode = G ∧
      c.item = .call made inside after) ∨
    ∃ root : TopLevel.Execution, rootNode root = G ∧
      made = ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩ ∧
      after = settledWorld root

/-- **What the reach carry observes of an item**: a call that ran code and was kept ran a frame of
the scope (`ReachedFrame`). -/
def ReachSeen (L : List Item) : Item → Prop
  | .call made inside after => made.ranCode = true → succeeded made.result = true →
      ∃ G, ReachedFrame L made inside after G
  | .step _ => True

/-- A call that ran code on the spine of a frame of the scope, and was kept, ran a frame of the
scope. -/
theorem RanAt.reached {L : List Item} {F : Frame.Run.Node} {i : Nat} (c : RanAt F i)
    (scope : ScopeFrame L F) (runs : PosmCodeRunsIn L) (kept : succeeded c.made.result = true) :
    ReachedFrame L c.made (did c.child) c.state.world c.childNode := by
  have ctx : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
  obtain ⟨e, rawP, keptP⟩ := c.returned_kept (scope.posmCoded c.node_mem) kept
  obtain ⟨e', rawM, keptM⟩ := c.returned_kept (scope.managerCoded c.node_mem) kept
  rw [rawP] at rawM
  cases rawM
  refine ⟨scope.child runs c kept,
    Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept), rfl,
    ctx.symm, rfl, ⟨e, rawP, keptP.sload_eq, keptM.sload_eq⟩, .inl ⟨F, i, c, scope, rfl, ?_⟩⟩
  unfold RanAt.item
  rw [ite_eq_left kept]

/-- **The reach carry**: in the scope of `L`, every item of what a frame did is `ReachSeen`. -/
theorem reachCarry {L : List Item} (runs : PosmCodeRunsIn L) :
    SpineCarry (ScopeFrame L) (fun _ => False) (fun _ => True) (ReachSeen L) where
  instruction := fun _ _ _ => trivial
  next := fun _ _ _ => trivial
  halt := fun _ _ _ _ _ _ => trivial
  callDone := fun _ _ _ => ⟨trivial, fun ran => nomatch ran⟩
  enter := fun _ _ _ => trivial
  rollback := fun _ _ _ _ => trivial
  jumped := fun _ _ jump => jump.elim
  descend := fun c frm _ _ kept _ => frm.child runs c kept
  returned := fun _ _ _ _ _ _ => trivial
  callSeen := by
    intro F i c frm _ _ _ _ kept
    refine ⟨c.childNode, ?_⟩
    have reached := RanAt.reached c frm runs kept
    rwa [ite_eq_left kept]

/-- **The reach carry over a recorded root.** -/
theorem reachRootRule {hist : History} {block : Block.Run hist.cfg} (inHistory : block ∈ hist.runs)
    (runs : PosmCodeRunsIn (blockDid block)) :
    RootRule block (fun _ => True)
      fun root => ∀ x ∈ everywhere [executionDid root], ReachSeen (blockDid block) x := by
  intro root inBlock codeP codeM entry _ _ _
  obtain ⟨-, settles⟩ := root_books codeP codeM entry
  have ctx : root.running.context = root.frame.message.context := (Frame.enterWith_run entry).2.1
  refine ⟨trivial, ((reachCarry runs).rootKept root
    (fun kept => ScopeFrame.ofRoot inHistory inBlock codeP codeM kept) trivial (fun _ => trivial)
    (fun _ _ => trivial) (fun _ _ => ?_)).2⟩
  unfold executionDid
  intro _ kept
  rw [ite_eq_left kept]
  obtain ⟨e, out, same⟩ := settles kept
  exact ⟨rootNode root, ScopeFrame.ofRoot inHistory inBlock codeP codeM kept, root_finished kept, rfl,
    ctx.symm, rfl, ⟨e, out, same⟩, .inr ⟨root, rfl, rfl, rfl⟩⟩

/-- **H1 over one block**: under the forks and with the contracts in place, every call of a block
after the reading that ran code and was kept ran a frame of the block's scope; besides, every call
the block lists to the position manager runs its code. -/
theorem call_reached {hist : History} {freshAt posmFreshAt readAt : Nat} (forks : UnderManagerForks hist)
    (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt) {blk : Block.Run hist.cfg}
    (member : blk ∈ hist.runs.drop (readAt + 1)) :
    PosmCodeRunsIn (blockDid blk) ∧ ManagerForwardsTo (blockDid blk) ∧
      ∀ made inside after, Item.call made inside after ∈ everywhere (blockDid blk) →
        made.ranCode = true → succeeded made.result = true →
        ∃ G, ReachedFrame (blockDid blk) made inside after G := by
  obtain ⟨j, inHist, le, rfl⟩ := exists_getElem_of_mem_drop member
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have inHistory : hist.runs[n + 1] ∈ hist.runs := List.getElem_mem _
  have persists : ∀ r ∈ hist.runs, CodePersistsFork r.fork :=
    fun r member => codePersistsFork_of_mem (forks r member)
  have runsAll := codeStaysStatement posmDelegatesToSelf hist freshAt posmFreshAt readAt forks placed
    (posmCodeHeldStatement hist freshAt posmFreshAt readAt forks placed)
  have forwardsAll := managerForwards hist freshAt posmFreshAt readAt forks placed
  obtain ⟨⟨⟨freshIn, freshM⟩, ⟨posmIn, freshP⟩⟩, freshLe, posmLe⟩ := placed
  have runs := runsAll _ (getElem_mem_drop inHist (by omega))
  have forwards := forwardsAll _ (getElem_mem_drop inHist (by omega))
  have codesN : CodesAt (hist.runs[n]'(Nat.lt_of_succ_lt inHist)).post.state :=
    ⟨(isHistory_code_cancun hist.isHistory persists Posm.code_size_ne Posm.code_not_designator
        posmFreshAt posmIn freshP.1).1 n _ (by omega),
      (isHistory_code_cancun hist.isHistory persists managerCode_size_ne Owed.managerCode_not_designator
        freshAt freshIn freshM.1).1 n _ (by omega)⟩
  have parent := consecutive_block_boundary hist.isHistory n inHist
  rw [parent] at codesN
  obtain ⟨-, roots⟩ := block_books (persists _ inHistory) (fun _ _ _ _ => trivial)
    (reachRootRule inHistory runs) ⟨codesN, trivial⟩
  exact ⟨runs, forwards, fun made inside after hm => seen_blockDid roots _ hm⟩

/-! ## 2. The request frame and its unlocking hop -/

/-- **H1, H2 and H4 for a call carrying a plain request** (`actionsRequest (.unlocking deadline)
acts`): the call ran a finished frame `G` of the block's scope running the position manager
(`ReachedFrame`, `PosmFrame`); and, if `G`'s `unlock` call succeeded, the unlocking hop of
`unlockHop`: the manager frame entered with `unlockRequest acts` and, within it, the finished
callback frame of the position manager entered with `callbackRequest acts`. -/
theorem request_reached {hist : History} {freshAt posmFreshAt readAt : Nat}
    (forks : UnderManagerForks hist) (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (readAt + 1))
    {made : Call} {inside : List Item} {after : World}
    (hm : Item.call made inside after ∈ everywhere (blockDid blk)) (posm : Lp.RunsPosm made.message.context)
    (ran : made.ranCode = true) (kept : succeeded made.result = true)
    {deadline : Nat} {acts : List PosmAction}
    (request : made.message.context.calldata = actionsRequest (.unlocking deadline) acts) :
    ∃ G, ReachedFrame (blockDid blk) made inside after G ∧ PosmFrame G ∧
      (UnlockSucceeds G →
        ∃ (i : Nat) (u : RanAt G i), u.f.message.context.recipient = manager ∧
          u.f.message.context.caller = Posm.addr ∧ u.f.message.context.calldata = unlockRequest acts ∧
          succeeded u.made.result = true ∧ Frame.rawFinished u.childNode.exit = true ∧
          ScopeFrame (blockDid blk) u.childNode ∧ ManagerFrame u.childNode ∧
          ∃ (j : Nat) (cb : RanAt u.childNode j), cb.f.message.context.recipient = Posm.addr ∧
            cb.f.message.context.caller = manager ∧ cb.f.message.context.value = 0 ∧
            cb.f.message.context.calldata = callbackRequest acts ∧ succeeded cb.made.result = true ∧
            Frame.rawFinished cb.childNode.exit = true ∧ ScopeFrame (blockDid blk) cb.childNode ∧
            PosmFrame cb.childNode) := by
  obtain ⟨runs, forwards, reach⟩ := call_reached forks placed member
  obtain ⟨G, reached⟩ := reach made inside after hm ran kept
  have recipient : G.start.context.recipient = Posm.addr := by rw [← reached.context]; exact posm.1
  refine ⟨G, reached, reached.scope.posmFrame recipient, fun unlockOk => ?_⟩
  exact unlockHop reached.scope runs forwards recipient reached.finished
    (by rw [← reached.context]; exact request) unlockOk

end Blanc.V4.Proof
