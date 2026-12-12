import Blanc.Composition.Uniswap.V4.Proof.AsAskedManagerSideReply
import Blanc.Uniswap.V4.Proof.ModifyLiquidityZeroNonempty
import Blanc.Chain.SpineCarry
import Blanc.Composition.Uniswap.V4.Proof.AsAskedManagerSide

/-!
# The manager's side of an addition or removal: the position after the update, at the frame

Internal lemmas for `v4_adds_as_asked_headline` and `v4_removes_as_asked_headline` (package WP3 of
the proof plan), for a seeded manager frame that ran `modifyLiquidity` and returned, entered with
books over the seeds.

* `join_holds_of_nonneg`: at the delta join, a change of zero or more leaves the position with
  liquidity (`liquidityJoin_snapshot_of_nonneg`, lifted from the model step the join reaches).
* `liquidity_updated_frame`: the update and updated nodes, the position's liquidity at the updated
  node (higher by the asked change), its snapshot there when it holds liquidity, the pool's two
  currencies distinct, and liquidity held at the updated node when the change is zero or more.
* `feesAfresh_at_call`: the snapshot conjunct of `FeesSettled` / `FeesSettledOnRemoval` at the
  manager's call (`positionLast_after_eq_snapshotGrowth_ofWalk`, `afterWords` from
  `callRan_afterWords` through `RanAt.callMade_mem`).
* `feesReported_at_call`: their first conjunct (`liq_in_moments`, `feesReported_eq_lpFeesOwed`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager

/-- The signed change in a modifyLiquidity request. Reading the call alone
also covers a request before its body or return world is available. -/
def requestedDelta (made : Call) : Int :=
  Blanc.CL.wrapI 256 (Blanc.Chain.calldataWord made.message.context.calldata 7)

/-- **A change of zero or more leaves the position with liquidity, at the delta join**: under the
join step's premises, with the pool's currencies distinct, the position the call names holds
liquidity in the join node's world, and that liquidity is its liquidity where the join's walk
starts plus the asked change. -/
theorem join_holds_of_nonneg {F R ne nf nj m : Frame.Run.Node} {S : List Bytes} {G : Ghost}
    {r : Nat} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) (rcx : R.start.context = F.start.context)
    (start : R = F ∨ ∃ c ∈ Frame.Run.spine F.run, (IsCallNode c || IsFinishNode c) = true ∧ c.parentNext = some R)
    (J : LiquidityJoinAtB R ne nf nj (frameKey F) (liquidityInputParams F.start.context.calldata) r off len liq
      c0 c1 x y z pd Wf Wc)
    (finish : SegEndN R m) (prior : PriorFrameHashes F R S) (keepPrice : PriorKeepsPrice F R S)
    (apart : PreApart (S ++ segPreN R m ++ constantPres))
    (fresh : FreshZero S (segPreN R m) (nodeWorldN R))
    (parse : ParseZero S (S ++ segPreN R m) (nodeWorldN R)) (rel : RelOn S (nodeWorldN R) G)
    (distinct : (frameKey F).currency0 ≠ (frameKey F).currency1) (nonneg : 0 ≤ liquidityAsked F) :
    0 < positionLiquidity (nodeWorldN nj) (liquidityPos F) ∧
      (positionLiquidity (nodeWorldN nj) (liquidityPos F) : Int) =
        positionLiquidity (nodeWorldN R) (liquidityPos F) + liquidityAsked F := by
  have ahead : m ∈ Frame.Run.spine nj.run := J.path.boundary finish.1 finish.2.1
  obtain ⟨-, stepAll⟩ := modifyLiquidity_join_step F R ne nf nj r _ off len liq c0 c1 x y z pd Wf Wc
    frame finished sized sel rcx start J
  obtain ⟨-, -, -, -, -, s, s', I, Rf, stepM, -, R', -, base, lowSeen, upSeen, posSeen, keySeen, ck, -⟩ :=
    stepAll S m G finish ahead prior keepPrice apart fresh parse rel
  exact ⟨(liquidityJoin_snapshot_of_nonneg I Rf stepM R' base lowSeen upSeen posSeen keySeen ck distinct
    nonneg).1, (liquidityJoin_readers I Rf stepM R' base lowSeen upSeen posSeen keySeen ck distinct).1⟩

/-- **The position after the update, at the frame**: for a seeded manager frame that ran
`modifyLiquidity` and returned, entered with books over the seeds, with update node `u` (whose world
is where the update segment starts, `n`) and updated node `m`: the position the call names holds at
`m` its liquidity at `n` plus the asked change; its snapshot at `m` is the growth inside its range
there when it holds liquidity; the pool's two currencies are distinct; and a change of zero or more
leaves it holding liquidity at `m`. -/
theorem liquidity_updated_frame {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {key : PoolKey} (idListed : key.idPre ∈ listed)
    {made : Call} {F : Frame.Run.Node} {G₀ : Ghost}
    (view : ManagerCallOnView made F) (facts : FrameEntryFacts F)
    (seeded : HashedAmong S₀ (did F.run))
    (hsel : calldataSelector F.start.context.calldata = selModifyLiquidity)
    (initial : RelOn (S₀ ++ listed) F.start.state.world G₀) :
    ∃ n m u : Frame.Run.Node, liquidityUpdateNode F = some u ∧ nodeWorldN u = nodeWorldN n ∧
      liquidityUpdatedNode F = some m ∧
      (positionLiquidity (nodeWorldN m) (liquidityPos F) : Int) =
        positionLiquidity (nodeWorldN n) (liquidityPos F) + liquidityAsked F ∧
      (0 < positionLiquidity (nodeWorldN m) (liquidityPos F) → ∀ i : Fin 2,
        positionLast (nodeWorldN m) (liquidityPos F) i =
          feeGrowthInsideAt (nodeWorldN m) (frameKey F) i (liquidityPos F).lo.val (liquidityPos F).hi.val) ∧
      (frameKey F).currency0 ≠ (frameKey F).currency1 ∧
      (0 ≤ liquidityAsked F → 0 < positionLiquidity (nodeWorldN m) (liquidityPos F)) := by
  let S := S₀ ++ listed
  have frame := view.frame
  have finished := view.finished
  have sized := facts.sized'
  have selW : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda :=
    managerSelectorWord_of_selector (by decide) (hsel.trans selModifyLiquidity_eq)
  obtain ⟨prev, n, m, u, Gs, -, segStart, finish, updStart, hu, hwu, updated, bs, -, keep⟩ :=
    liquidity_updateSegment_books apart idListed view facts seeded hsel initial
  have track : ∀ b ∈ segPreN n m, b ∈ S := fun b hb => by
    obtain ⟨w, within, hashed⟩ := List.mem_filterMap.mp hb
    exact List.mem_append_left _ (spine_hashes_mem_seeds seeded frame.runsAs w
      (mem_spine_trans segStart.mem (List.mem_of_mem_take within)) b hashed)
  have apartM : PreApart (S ++ segPreN n m ++ constantPres) := preApart_sub apart fun b hb => by
    rcases List.mem_append.mp hb with left | c
    · exact List.mem_append_left _ ((List.mem_append.mp left).elim id (track b))
    · exact List.mem_append_right _ c
  have freshM : FreshZero S (segPreN n m) (nodeWorldN n) :=
    fun b hb absent => (absent (track b hb)).elim
  have parseM : ParseZero S (S ++ segPreN n m) (nodeWorldN n) := by
    have same (b : Bytes) : b ∈ S ++ segPreN n m ↔ b ∈ S :=
      ⟨fun h => (List.mem_append.mp h).elim id (track b), List.mem_append_left _⟩
    exact ⟨fun a ha new => (new (mem_claimHoldersOf_iff.mpr ((same _).mp (mem_claimHoldersOf_iff.mp ha)))).elim,
      fun k hk new => (new ((mem_poolKeysOf_congr same k).mp hk)).elim,
      fun _ _ _ _ new hm => (new ((same _).mp hm)).elim⟩
  have prior : PriorFrameHashes F n S := priorFrameHashes_of_seeds seeded frame.runsAs listed
  have keepPrice : PriorKeepsPrice F n S := fun hb nz => keep (frameKey F) hb nz
  obtain ⟨-, c1, c7, -, -, distinct⟩ := modifyLiquidity_feesOwed frame finished sized selW updStart finish prior
    keepPrice apartM freshM parseM bs
  refine ⟨n, m, u, hu, hwu, updated, c1, c7, distinct, fun nonneg => ?_⟩
  have atJoin : 0 < positionLiquidity (nodeWorldN n) (liquidityPos F) + liquidityAsked F := by
    by_cases runs : hookRunsBefore F
    · obtain ⟨site, siteF, siteBound, next, -, rcx, -, -, -, ne, nf, nj, r, off, len, lq, c0, c1', x, y,
          z, pd, Wf, Wc, J⟩ := beforeHook_join frame finished sized selW updStart finish.1 finish.2.1 runs
      obtain ⟨pos, eq⟩ := join_holds_of_nonneg frame finished sized selW rcx
        (Or.inr ⟨site, siteF, siteBound, next⟩) J finish prior keepPrice apartM freshM parseM bs distinct nonneg
      omega
    · have skip := liquidity_skip_of_not_before frame finished sized selW updStart finish runs
      obtain ⟨-, hn, -, -⟩ := liquidity_skip_update frame finished sized selW skip updStart
      subst n
      obtain ⟨_, _, _, B⟩ := manager_modifyLiquidity_body frame finished sized selW finish.1 finish.2.1 skip
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, J⟩ := B.join finish.1 finish.2.1
      obtain ⟨pos, eq⟩ := join_holds_of_nonneg frame finished sized selW rfl (Or.inl rfl) J finish prior
        keepPrice apartM freshM parseM bs distinct nonneg
      omega
  omega

/-- The liquidity call a spine node ran, with what its code did, is the node's own call. -/
theorem _root_.Blanc.Chain.CallView.RanAt.callMade_mem {P : Frame.Run.Node} {i : Nat} (c : RanAt P i)
    (success : succeeded c.made.result = true) :
    (⟨c.made, did c.child, c.state.world⟩ : CallMade) ∈ callsAmong (nodeRawItems c.node) := by
  simp only [RanAt.node, nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero,
    callsAmong, List.filterMap_cons, List.filterMap_nil, List.mem_singleton]
  have kept : succeeded (c.raw >>= settle c.f) = true := success
  rw [ite_eq_left kept]
  rfl

/-- **The fees owed count afresh after the manager's liquidity call**, at the call: for a call `c`
on the spine of a frame that ran a seeded manager frame for `modifyLiquidity` and succeeded, entered
with books over the seeds, if no operation inside the manager's frame after its update is a
liquidity call on the position `c` names, and liquidity remains (the position holds some where
the call reads the pool after the change, or the change is zero or more), then on each side the
position's snapshot in the world the caller resumes in is the growth inside its range where the
manager took it (`snapshotWorld`). -/
theorem feesAfresh_at_call {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {key : PoolKey} (idListed : key.idPre ∈ listed)
    {P : Frame.Run.Node} {i : Nat} (c : RanAt P i) {G₀ : Ghost}
    (coded : ((nodeWorldN c.node).state.get manager).code.size ≠ 0)
    (view : ManagerCallOnView c.made c.childNode) (facts : FrameEntryFacts c.childNode)
    (seeded : HashedAmong S₀ (did c.child)) (hpoolId : (frameKey c.childNode).id = key.id)
    (hsel : calldataSelector c.childNode.start.context.calldata = selModifyLiquidity)
    (initial : RelOn (S₀ ++ listed) c.cr.state.world G₀)
    (untouched : ∀ m ∈ Frame.Run.spine c.childNode.run, ∀ op ∈ opsOf key (nodeRawItems m),
      ¬ op.IsLiquidityCallOn (positionNamed c.made))
    (remains : 0 < (positionLiquidity (readsPoolIn c.made (did c.child)) (positionNamed c.made) : Int) +
        requestedDelta c.made ∨
      0 < requestedDelta c.made ∨
      requestedDelta c.made = 0)
    (side : Side) :
    positionLast c.state.world (positionNamed c.made) side.idx =
      feeGrowthInsideAt (snapshotWorld ⟨c.made, did c.child, c.state.world⟩) (positionNamed c.made).key
        side.idx (positionNamed c.made).lo (positionNamed c.made).hi := by
  have ctxEq : c.made.message.context = c.childNode.start.context := (Frame.enter_run_context c.entered).symm
  have reply : ∀ out sf, c.childNode.exit = .ok (.finished out sf) → replyBytes? c.made.result = some out :=
    fun _ _ hex => settle_call_output hex view.success
  obtain ⟨n, m, u, hu, hwu, updated, c1, -, -, lift⟩ :=
    liquidity_updated_frame apart idListed view facts seeded hsel initial
  have named : positionNamed c.made = liquidityPos c.childNode := positionNamed_eq_liquidityPos ctxEq
  have asked : requestedDelta c.made = liquidityAsked c.childNode :=
    liquidityAsked_eq view.calldata
  have reads : readsPoolIn c.made (did c.child) = nodeWorldN n :=
    (readsPoolIn_eq_liquidityUpdateNode view hsel hu).trans hwu
  have holds : 0 < positionLiquidity (nodeWorldN m) (positionNamed c.made) := by
    rw [named]
    rw [reads, asked, named] at remains
    rcases remains with pos | pos | zero
    · omega
    · exact lift (le_of_lt pos)
    · exact lift (le_of_eq zero.symm)
  obtain ⟨u', hu', hm⟩ := liquidityUpdatedNode_spec updated
  have mF : m ∈ Frame.Run.spine c.childNode.run :=
    mem_spine_trans (liquidityUpdateNode_mem hu') (List.mem_of_find?_eq_some hm)
  have head : c.node.head = .callRan c.f c.cr c.raw c.pc c.state := rfl
  exact positionLast_after_eq_snapshotGrowth_ofWalk apart idListed view facts rfl ctxEq reply seeded hpoolId
    hsel initial updated (callRan_afterWords head coded (c.callMade_mem view.success) view.success)
    (untouched m mF) holds side.idx

/-- **The fees the manager's reply reports are what the position was owed**, at the call: a
successful liquidity call on the position `t` names in world `w`, done in a block after the
manager's fresh reading, under the headlines' hash premise for that position, reports on each side
the fees owed to position `t` where the call reads the pool, when the position `t` names there is
the same one and the pool has two currencies: `FeesSettled`'s first conjunct. -/
theorem feesReported_at_call {hist : History} (forks : UnderManagerForks hist) {freshAt : Nat}
    (fresh : FreshAtBlockEnd hist freshAt) {blk : Block.Run hist.cfg} (inBlk : blk ∈ hist.runs.drop (freshAt + 1))
    {liq : CallMade} (member : Item.call liq.call liq.inside liq.after ∈ everywhere (blockDid blk))
    (isOp : isOpOn (positionNamed liq.call).key liq.call = true)
    (hsel : calldataSelector liq.call.message.context.calldata = selModifyLiquidity)
    {w : World} {t : U256} {a : Address} (apart : PositionSlotsApart hist w t a)
    (named : positionNamed liq.call = Lp.position w t)
    (record : Lp.position (readsPoolIn liq.call liq.inside) t = Lp.position w t)
    (distinct : (Lp.position w t).key.currency0 ≠ (Lp.position w t).key.currency1)
    {out : Bytes} (reply : replyBytes? liq.call.result = some out) (side : Side) :
    feesReported out side = Lp.feesOwed (readsPoolIn liq.call liq.inside) t side.idx := by
  rw [named] at isOp
  obtain ⟨place, atPlace⟩ := liq_in_moments inBlk member isOp
  exact feesReported_eq_lpFeesOwed forks fresh (noSlotCollision_of_positionSlotsApart apart) atPlace
    ⟨hsel, named⟩ reply record distinct side

end Blanc.V4.Proof
