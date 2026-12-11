import Blanc.Uniswap.V4.Proof.AsAskedManagerSideFees
import Blanc.Uniswap.V4.Proof.AsAskedManagerSideBooks
import Blanc.Uniswap.V4.Headline.IntegrityRemovals

/-!
# The manager's side of an addition or removal, in the headlines' vocabulary

Package WP3's summaries for `v4_adds_as_asked_headline` and `v4_removes_as_asked_headline`: for the
position manager's liquidity call, found as a call `c` on the spine of its action frame in a block
after the reading, under the headlines' history and hash premises, the manager's side of `Charged`
(`Credited`) and of `FeesSettled` (`FeesSettledOnRemoval`), with the snapshot read where the caller
resumes (`managerSide_adds`, `managerSide_removes`). Each remaining premise names the package that
delivers it: the action frame and the call's place (WP1, WP2), the call's calldata and reply (WP2),
the position the call names and its record where the call reads the pool (WP2, WP5, WP6), and that
no liquidity call on the position runs inside the manager's frame (request isolation).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.Lift

/-- **The manager's side, from the call on the action frame's spine**: the facts every summary
needs, in one place. -/
theorem managerSide_core {hist : History} {freshAt posmFreshAt readAt : Nat}
    (forks : UnderManagerForks hist) (inPlace : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    {blk : Block.Run hist.cfg} (inBlk : blk ∈ hist.runs.drop (readAt + 1))
    {P : Frame.Run.Node} {i : Nat} (c : RanAt P i) (factsP : FrameEntryFacts P)
    (itemIn : c.item ∈ everywhere (blockDid blk))
    (toManager : c.childNode.start.context.recipient = manager)
    (hsel : calldataSelector c.made.message.context.calldata = selModifyLiquidity)
    (kept : succeeded c.made.result = true)
    {after : World} {t : U256} {a : Address} (apart : PositionSlotsApart hist after t a)
    (named : positionNamed c.made = Lp.position after t) :
    let S₀ := managerHashed hist
    let listed := (Lp.position after t).readPre
    PreApart (S₀ ++ listed ++ constantPres) ∧ (positionNamed c.made).key.idPre ∈ listed ∧
      ManagerCallOnView c.made c.childNode ∧ FrameEntryFacts c.childNode ∧
      c.made.message.context = c.childNode.start.context ∧
      (∀ out sf, c.childNode.exit = .ok (.finished out sf) → replyBytes? c.made.result = some out) ∧
      HashedAmong S₀ (did c.child) ∧
      calldataSelector c.childNode.start.context.calldata = selModifyLiquidity ∧
      (∃ G, RelOn (S₀ ++ listed) c.cr.state.world G) ∧
      blk ∈ hist.runs.drop (freshAt + 1) ∧ FreshAtBlockEnd hist freshAt ∧
      Item.call c.made (did c.child) c.state.world ∈ everywhere (blockDid blk) ∧
      isOpOn (positionNamed c.made).key c.made = true := by
  intro S₀ listed
  have ctx : c.made.message.context = c.childNode.start.context := (Frame.enter_run_context c.entered).symm
  have facts : FrameEntryFacts c.childNode := factsP.childAt c.node_mem c.child c.stepped c.entered
  have frame : ManagerFrame c.childNode :=
    ⟨beq_iff_eq.mpr toManager, facts.executes toManager, facts.entered, facts.noStateGas⟩
  have view : ManagerCallOnView c.made c.childNode :=
    ⟨frame, Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept), rfl, kept,
      congrArg CallContext.calldata ctx, congrArg CallContext.recipient ctx, rfl⟩
  have member : Item.call c.made (did c.child) c.state.world ∈ everywhere (blockDid blk) := by
    have item := itemIn
    unfold RanAt.item at item
    rwa [ite_eq_left kept] at item
  have inHist : blk ∈ hist.runs := List.mem_of_mem_drop inBlk
  have inBlk' : blk ∈ hist.runs.drop (freshAt + 1) := List.drop_subset_drop_left _ (Nat.succ_le_succ inPlace.2.1) inBlk
  have fresh : FreshAtBlockEnd hist freshAt := inPlace.1.1
  obtain ⟨seeded, apartP, idListed⟩ := managerSeeds_of_positionSlotsApart inHist member apart
  have idNamed : (positionNamed c.made).key.idPre ∈ listed := by rw [named]; exact idListed
  have books := relOn_at_call_of_block forks (noSlotCollision_of_positionSlotsApart apart) fresh idListed inBlk'
    member rfl
  have isOp : isOpOn (positionNamed c.made).key c.made = true := by
    have runs : RunsAs manager c.made.message.context = true := by
      unfold RunsAs; rw [view.recipient]; exact frame.runsAs
    unfold isOpOn
    exact decide_eq_true ⟨runs, rfl, kept, Or.inr (Or.inr hsel), rfl⟩
  exact ⟨apartP, idNamed, view, facts, ctx, fun _ _ hex => settle_call_output hex kept, seeded,
    view.calldata ▸ hsel, books, inBlk', fresh, member, isOp⟩

/-- **The manager's side of an addition**, in the headlines' vocabulary: for the position manager's
liquidity call `c` on its action frame's spine, in a block after the reading, under the headline's
history and hash premises: when the hook can take no share, the charge net of fees is the
specification's amount (`Charged`'s second conjunct); the fees reported are the fees owed where the
call reads the pool (`FeesSettled`'s first); and the position's snapshot where the caller resumes is
the growth inside its range where the manager took it (`FeesSettled`'s second, at the call). -/
theorem managerSide_adds {hist : History} {freshAt posmFreshAt readAt : Nat}
    (forks : UnderManagerForks hist) (inPlace : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    {blk : Block.Run hist.cfg} (inBlk : blk ∈ hist.runs.drop (readAt + 1))
    {P : Frame.Run.Node} {i : Nat} (c : RanAt P i) (factsP : FrameEntryFacts P)
    (itemIn : c.item ∈ everywhere (blockDid blk))
    (coded : ((nodeWorldN c.node).state.get manager).code.size ≠ 0)
    (toManager : c.childNode.start.context.recipient = manager)
    (hsel : calldataSelector c.made.message.context.calldata = selModifyLiquidity)
    (kept : succeeded c.made.result = true)
    {out : Bytes} (reply : replyBytes? c.made.result = some out)
    {after : World} {t : U256} {a : Address} (apart : PositionSlotsApart hist after t a)
    (named : positionNamed c.made = Lp.position after t)
    (record : Lp.position (readsPoolIn c.made (did c.child)) t = Lp.position after t)
    (untouched : ∀ m ∈ Frame.Run.spine c.childNode.run, ∀ op ∈ opsOf (positionNamed c.made).key (nodeRawItems m),
      ¬ op.IsLiquidityCallOn (positionNamed c.made))
    (ask : AddAsk)
    (asked : (⟨c.made, did c.child, c.state.world⟩ : PoolOp).liquidityAsked = (ask.liquidity.val : Int)) :
    (HookTakesNoShare (positionNamed c.made).key ask.liquidity.val → ∀ side, netOfFees out side =
        -(Blanc.CL.principalUp side.idx ask.liquidity.val (positionNamed c.made).lo (positionNamed c.made).hi
          (sqrtPrice (readsPoolIn c.made (did c.child)) (positionNamed c.made).key)
          (tick (readsPoolIn c.made (did c.child)) (positionNamed c.made).key) : Int)) ∧
      (∀ side : Side, feesReported out side = Lp.feesOwed (readsPoolIn c.made (did c.child)) t side.idx) ∧
      (∀ side : Side, positionLast c.state.world (positionNamed c.made) side.idx =
        feeGrowthInsideAt (snapshotWorld ⟨c.made, did c.child, c.state.world⟩) (positionNamed c.made).key
          side.idx (positionNamed c.made).lo (positionNamed c.made).hi) := by
  obtain ⟨apartP, idListed, view, facts, ctx, replyF, seeded, hselF, ⟨G₀, initial⟩, inBlk', fresh, member,
    isOp⟩ := managerSide_core forks inPlace inBlk c factsP itemIn toManager hsel kept apart named
  obtain ⟨_n, _m, _u, -, -, -, -, -, distinct, -⟩ := liquidity_updated_frame apartP idListed view facts seeded hselF initial
  have hpoolId : (frameKey c.childNode).id = (positionNamed c.made).key.id := by
    rw [positionNamed_eq_liquidityPos ctx]; rfl
  have distinctT : (Lp.position after t).key.currency0 ≠ (Lp.position after t).key.currency1 := by
    rw [← named, positionNamed_eq_liquidityPos ctx]; exact distinct
  have remains : 0 < (positionLiquidity (readsPoolIn c.made (did c.child)) (positionNamed c.made) : Int) +
        (⟨c.made, did c.child, c.state.world⟩ : PoolOp).liquidityAsked ∨
      0 < (⟨c.made, did c.child, c.state.world⟩ : PoolOp).liquidityAsked ∨
      (⟨c.made, did c.child, c.state.world⟩ : PoolOp).liquidityAsked = 0 := by
    rw [asked]
    rcases Nat.eq_zero_or_pos ask.liquidity.val with zero | pos
    · exact Or.inr (Or.inr (by rw [zero]; rfl))
    · exact Or.inr (Or.inl (by exact_mod_cast pos))
  refine ⟨fun noShare side => ?_, fun side => ?_, fun side => ?_⟩
  · exact netOfFees_exact_add (liq := ⟨c.made, did c.child, c.state.world⟩) apartP idListed view facts rfl ctx replyF seeded hselF initial asked noShare reply side
  · exact feesReported_at_call (liq := ⟨c.made, did c.child, c.state.world⟩) forks fresh inBlk' member isOp hsel
      apart named record distinctT reply side
  · exact feesAfresh_at_call apartP idListed c coded view facts seeded hpoolId hselF initial untouched remains side

/-- **The manager's side of a removal**, in the headlines' vocabulary: as `managerSide_adds`, with
the credit net of fees the specification's amount when the hook's after-remove returns-delta bit is
clear (`Credited`'s second conjunct), and the snapshot conjunct when liquidity remains where the
call reads the pool. -/
theorem managerSide_removes {hist : History} {freshAt posmFreshAt readAt : Nat}
    (forks : UnderManagerForks hist) (inPlace : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    {blk : Block.Run hist.cfg} (inBlk : blk ∈ hist.runs.drop (readAt + 1))
    {P : Frame.Run.Node} {i : Nat} (c : RanAt P i) (factsP : FrameEntryFacts P)
    (itemIn : c.item ∈ everywhere (blockDid blk))
    (coded : ((nodeWorldN c.node).state.get manager).code.size ≠ 0)
    (toManager : c.childNode.start.context.recipient = manager)
    (hsel : calldataSelector c.made.message.context.calldata = selModifyLiquidity)
    (kept : succeeded c.made.result = true)
    {out : Bytes} (reply : replyBytes? c.made.result = some out)
    {after : World} {t : U256} {a : Address} (apart : PositionSlotsApart hist after t a)
    (named : positionNamed c.made = Lp.position after t)
    (record : Lp.position (readsPoolIn c.made (did c.child)) t = Lp.position after t)
    (untouched : ∀ m ∈ Frame.Run.spine c.childNode.run, ∀ op ∈ opsOf (positionNamed c.made).key (nodeRawItems m),
      ¬ op.IsLiquidityCallOn (positionNamed c.made))
    (ask : RemoveAsk)
    (asked : (⟨c.made, did c.child, c.state.world⟩ : PoolOp).liquidityAsked = -(ask.liquidity.val : Int)) :
    (hookHas (positionNamed c.made).key.hooks 0 = false → ∀ side, netOfFees out side =
        (Blanc.CL.principalDown side.idx ask.liquidity.val (positionNamed c.made).lo (positionNamed c.made).hi
          (sqrtPrice (readsPoolIn c.made (did c.child)) (positionNamed c.made).key)
          (tick (readsPoolIn c.made (did c.child)) (positionNamed c.made).key) : Int)) ∧
      (∀ side : Side, feesReported out side = Lp.feesOwed (readsPoolIn c.made (did c.child)) t side.idx) ∧
      ((ask.liquidity.val : Int) < positionLiquidity (readsPoolIn c.made (did c.child)) (positionNamed c.made) →
        ∀ side : Side, positionLast c.state.world (positionNamed c.made) side.idx =
          feeGrowthInsideAt (snapshotWorld ⟨c.made, did c.child, c.state.world⟩) (positionNamed c.made).key
            side.idx (positionNamed c.made).lo (positionNamed c.made).hi) := by
  obtain ⟨apartP, idListed, view, facts, ctx, replyF, seeded, hselF, ⟨G₀, initial⟩, inBlk', fresh, member,
    isOp⟩ := managerSide_core forks inPlace inBlk c factsP itemIn toManager hsel kept apart named
  obtain ⟨_n, _m, _u, -, -, -, -, -, distinct, -⟩ := liquidity_updated_frame apartP idListed view facts seeded hselF initial
  have hpoolId : (frameKey c.childNode).id = (positionNamed c.made).key.id := by
    rw [positionNamed_eq_liquidityPos ctx]; rfl
  have distinctT : (Lp.position after t).key.currency0 ≠ (Lp.position after t).key.currency1 := by
    rw [← named, positionNamed_eq_liquidityPos ctx]; exact distinct
  refine ⟨fun noShare side => ?_, fun side => ?_, fun guard side => ?_⟩
  · exact netOfFees_exact_remove (liq := ⟨c.made, did c.child, c.state.world⟩) apartP idListed view facts rfl ctx replyF seeded hselF initial asked noShare reply
      side
  · exact feesReported_at_call (liq := ⟨c.made, did c.child, c.state.world⟩) forks fresh inBlk' member isOp hsel
      apart named record distinctT reply side
  · exact feesAfresh_at_call apartP idListed c coded view facts seeded hpoolId hselF initial untouched
      (Or.inl (by rw [asked]; omega)) side

end Blanc.V4.Proof
