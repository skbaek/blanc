import Blanc.Composition.Uniswap.V4.Proof.ConductGivesKept
import Blanc.Composition.Uniswap.V4.Proof.AsAskedUnlockWalk
import Blanc.Composition.Uniswap.V4.Headline.Conduct
import Blanc.Lift.CreationCollision

/-!
# From a call of a block to the frame it ran (WP1: H1, H2, H4)

Goal `blanc-uniswap-line-v1`, WP1 of the additions/removals proof plan (§2, H1, H2, H4).

* **Calls to the position manager run code** (`doneAt_not_posm`): no kept call that a frame of the
  scope sends to the position manager finishes at entry, since its code address is the position
  manager's (`ScopeFrame.posm_spawn_route`), at or above `0x200`.

* **H1, item to frame** (`reachCarry`, `reachRootRule`, `call_reached`): every call among what a
  block after the reading did and kept, that ran code or was sent to the position manager, ran a
  frame `G` of the block's
  scope (`ReachedFrame`): `G` starts in the call's start world with the call's context, what the
  call lists inside it is what `G` did, `G`'s exit returns the two contracts' books to the world the
  caller resumed in, and the call is either a call `c` on the spine of a frame of the scope with
  `c.childNode = G` or a recorded root with `rootNode root = G`. The carry is a `SpineCarry` with
  `Frm = ScopeFrame (blockDid blk)`, a trivial invariant, and the observation `ReachSeen`.
* **H2, request frame finished**: `ReachedFrame.finished`, from the call's success.
* **H4, the unlocking entry** (`request_reached`): a call carrying the plain request
  `actionsRequest (.unlocking deadline) acts` ran a position-manager frame of the scope whose
  `unlock` call (it succeeded: `modifyLiquidities_unlock_ok`) is a call that ran a manager frame with
  `unlockRequest acts`, within which the `unlockCallback` call ran a finished position-manager
  frame with `callbackRequest acts` (`unlockHop`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.Lift

/-! ## 0. No call to the position manager finishes at entry -/

/-- **A `DELEGATECALL`'s code address is its code operand** unless precompiles are disabled, on a
fork without state gas. -/
theorem delegatecall_spawn_codeAddress {ctx : CallContext} {s : Frame.State} {f : Frame} {p : Pending}
    {g : U256} {a : Address} {rest : List U256}
    (hn : ctx.block.rules.stateGas = none) (hstack : s.machine.stack = g :: a.toU256 :: rest)
    (spawn : MessageOp.step ctx s .delegatecall = .spawn f p) :
    f.message.disablePrecompiles = false → f.message.codeAddress = some a := by
  simp only [MessageOp.step, hn, Frame.State.pop, Frame.State.popToAddress,
    Frame.State.liftMachineValue, Machine.pop, Machine.popToAddress, hstack, toAddress_toU256,
    Frame.State.withMachine, bind, Except.bind] at spawn
  have spawned := CreationCollision.ofExcept_eq_spawn spawn
  split at spawned
  · cases spawned
  split at spawned
  · cases spawned
  split at spawned
  · cases spawned
  split at spawned
  · cases spawned
  split at spawned
  · cases spawned
  have hstep := Except.ok.inj spawned
  unfold prepareCall.step at hstep
  split at hstep
  · have pushed := CreationCollision.ofExcept_eq_spawn hstep
    obtain ⟨t, -, hpure⟩ := Except.bind_eq_ok pushed
    cases hpure
  · cases hstep
    intro on
    simp only [callMessage] at on ⊢
    exact congrArg some (accessDelegation_direct _ _ _ on)

/-- **A `CALLCODE`'s child runs at its caller's recipient**, on a fork without state gas. -/
theorem callcode_spawn_recipient {ctx : CallContext} {s : Frame.State} {f : Frame} {p : Pending}
    (hn : ctx.block.rules.stateGas = none) (spawn : MessageOp.step ctx s .callcode = .spawn f p) :
    f.message.context.recipient = ctx.recipient := by
  simp only [MessageOp.step, hn, bind, Except.bind] at spawn
  have spawned := CreationCollision.ofExcept_eq_spawn spawn
  repeat (split at spawned; · cases spawned)
  split at spawned
  · split at spawned <;> cases spawned
  · have hstep := Except.ok.inj spawned
    unfold prepareCall.step at hstep
    split at hstep
    · have pushed := CreationCollision.ofExcept_eq_spawn hstep
      obtain ⟨t, -, hpure⟩ := Except.bind_eq_ok pushed
      cases hpure
    · cases hstep
      rfl

/-- **A child a frame of the scope sends to the position manager runs at its code address**, unless
precompiles are disabled: a `CALL` or `STATICCALL` runs its recipient's code address; a
`DELEGATECALL` or `CALLCODE` keeps the sending frame's address, so the sending frame runs as the
position manager, which sends no `CALLCODE` and delegates only to its own address
(`posmDelegatesToSelf`); a creation is not sent to an address holding code. -/
theorem ScopeFrame.posm_spawn_route {L : List Item} {F x : Frame.Run.Node} (scope : ScopeFrame L F)
    (hx : x ∈ Frame.Run.spine F.run) {f : Frame} {p : Pending} {pc : Nat}
    (hs : step x.start = .ok (.spawn f p pc)) (toPosm : f.message.context.recipient = Posm.addr) :
    f.message.disablePrecompiles = false → f.message.codeAddress = some f.message.context.recipient := by
  have hctx : x.start.context = F.start.context := spine_context_of_mem hx
  have hn : x.start.context.block.rules.stateGas = none := by rw [hctx]; exact scope.facts.noStateGas
  obtain ⟨op, hop, ho⟩ := spawn_opcode hs
  have posmFrameOf : x.start.context.recipient = Posm.addr → PosmFrame F := fun h =>
    scope.posmFrame (by rw [← hctx]; exact h)
  cases op with
  | call => exact call_spawn_codeAddress hn ho
  | staticcall => exact staticcall_spawn_codeAddress hn ho
  | callcode =>
    have frame := posmFrameOf ((callcode_spawn_recipient hn ho).symm.trans toPosm)
    obtain ⟨kinds, -⟩ := posmDelegatesToSelf F frame x hx .callcode hop
    rcases kinds with k | k | k <;> cases k
  | delegatecall =>
    have same : x.start.context.recipient = Posm.addr :=
      (delegatecall_spawn_recipient hn ho).symm.trans toPosm
    have frame := posmFrameOf same
    obtain ⟨-, operand⟩ := posmDelegatesToSelf F frame x hx .delegatecall hop
    obtain ⟨g, rest, hstack⟩ := operand rfl
    rw [← hctx, same] at hstack
    rw [toPosm]
    exact delegatecall_spawn_codeAddress hn hstack ho
  | create =>
    have kind := message_create_kind x.start.context x.start.state
    rw [ho] at kind
    rcases create_recipient_ne hs (scope.posmCoded hx) with k | ne
    · cases kind.symm.trans k
    · exact (ne toPosm).elim
  | create2 =>
    have kind := message_create2_kind x.start.context x.start.state
    rw [ho] at kind
    rcases create_recipient_ne hs (scope.posmCoded hx) with k | ne
    · cases kind.symm.trans k
    · exact (ne toPosm).elim

/-- **No kept call to the position manager on a frame of the scope finished at entry.** -/
theorem doneAt_not_posm {L : List Item} {F : Frame.Run.Node} {i : Nat} (c : DoneAt F i)
    (scope : ScopeFrame L F) (toPosm : c.f.message.context.recipient = Posm.addr)
    (kept : succeeded c.result = true) : False := by
  have hx : (⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩ : Frame.Run.Node) ∈
      Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  obtain ⟨res, hres⟩ : ∃ res, c.result = .ok res := by
    cases h : c.result with
    | error e => rw [h] at kept; cases kept
    | ok res => exact ⟨res, rfl⟩
  have small := enter_done_small (scope.posm_spawn_route hx c.stepped toPosm) (hres ▸ c.entered)
  rw [toPosm] at small
  exact absurd small (by have := posm_big; omega)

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

/-- **What the reach carry observes of an item**: a call that ran code, or was sent to the position
manager, and was kept ran a frame of the scope (`ReachedFrame`). -/
def ReachSeen (L : List Item) : Item → Prop
  | .call made inside after =>
      (made.ranCode = true ∨ made.message.context.recipient = Posm.addr) →
        succeeded made.result = true → ∃ G, ReachedFrame L made inside after G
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
  callDone := fun c frm _ => ⟨trivial, fun ran kept => by
    rcases ran with ran | toPosm
    · nomatch ran
    · exact (doneAt_not_posm c frm toPosm kept).elim⟩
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
after the reading that ran code (or was sent to the position manager: no such call finishes at
entry, `doneAt_not_posm`) and was kept ran a frame of the block's scope; besides, every call
the block lists to the position manager runs its code. -/
theorem call_reached {hist : History} {freshAt posmFreshAt readAt : Nat} (forks : UnderManagerForks hist)
    (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt) {blk : Block.Run hist.cfg}
    (member : blk ∈ hist.runs.drop (readAt + 1)) :
    PosmCodeRunsIn (blockDid blk) ∧ ManagerForwardsTo (blockDid blk) ∧
      ∀ made inside after, Item.call made inside after ∈ everywhere (blockDid blk) →
        (made.ranCode = true ∨ made.message.context.recipient = Posm.addr) →
        succeeded made.result = true → ∃ G, ReachedFrame (blockDid blk) made inside after G := by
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
(`ReachedFrame`, `PosmFrame`); and, since `G` finished, its `unlock` call succeeded
(`modifyLiquidities_unlock_ok`), so the unlocking hop of `unlockHop`: the manager frame entered with `unlockRequest acts` and, within it, the finished
callback frame of the position manager entered with `callbackRequest acts`. -/
theorem request_reached {hist : History} {freshAt posmFreshAt readAt : Nat}
    (forks : UnderManagerForks hist) (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (readAt + 1))
    {made : Call} {inside : List Item} {after : World}
    (hm : Item.call made inside after ∈ everywhere (blockDid blk)) (posm : Lp.RunsPosm made.message.context)
    (kept : succeeded made.result = true)
    {deadline : Nat} {acts : List PosmAction}
    (request : made.message.context.calldata = actionsRequest (.unlocking deadline) acts) :
    ∃ G, ReachedFrame (blockDid blk) made inside after G ∧ PosmFrame G ∧
        ∃ (i : Nat) (u : RanAt G i), u.f.message.context.recipient = manager ∧
          u.f.message.context.caller = Posm.addr ∧ u.f.message.context.calldata = unlockRequest acts ∧
          succeeded u.made.result = true ∧ Frame.rawFinished u.childNode.exit = true ∧
          ScopeFrame (blockDid blk) u.childNode ∧ ManagerFrame u.childNode ∧
          ∃ (j : Nat) (cb : RanAt u.childNode j), cb.f.message.context.recipient = Posm.addr ∧
            cb.f.message.context.caller = manager ∧ cb.f.message.context.value = 0 ∧
            cb.f.message.context.calldata = callbackRequest acts ∧ succeeded cb.made.result = true ∧
            Frame.rawFinished cb.childNode.exit = true ∧ ScopeFrame (blockDid blk) cb.childNode ∧
            PosmFrame cb.childNode := by
  obtain ⟨runs, forwards, reach⟩ := call_reached forks placed member
  obtain ⟨G, reached⟩ := reach made inside after hm (.inr posm.1) kept
  have recipient : G.start.context.recipient = Posm.addr := by rw [← reached.context]; exact posm.1
  have frame := reached.scope.posmFrame recipient
  have requestG : G.start.context.calldata = actionsRequest (.unlocking deadline) acts := by
    rw [← reached.context]; exact request
  have sel : entrySelector G = selModifyLiquidities := by
    unfold entrySelector
    rw [requestG, actionsRequest, List.append_assoc, List.append_assoc,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  exact ⟨G, reached, frame, unlockHop reached.scope runs forwards recipient reached.finished requestG
    (modifyLiquidities_unlock_ok frame reached.scope.facts.frameSized_core sel reached.finished)⟩

end Blanc.V4.Proof
