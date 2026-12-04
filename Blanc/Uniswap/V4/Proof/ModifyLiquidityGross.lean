import Blanc.Uniswap.V4.Proof.F2Integrity
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHook
import Blanc.Chain.SegmentBridgeEnd
import Blanc.Uniswap.V4.Proof.ModifyLiquiditySlots
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityStoreCount

/-! The packed tick words written by the deployed liquidity update. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager

/-- Every store of a liquidity update writes a record word, with the packed update and
clear instruction identified when the written word is the tick's gross-liquidity word. -/
def LiquidityStoreKindH (p : Pos) (H : List Bytes) (w : Frame.Run.Node) : Prop :=
  (∃ j < 3, (SStoreKey w).toNat = hashSlot (positionPre p) j) ∨
    (∃ off : Fin 3, (SStoreKey w).toNat = hashSlot (tickPre p.key p.lo) off.val ∧
      tickStoreKind true off w) ∨
    (∃ off : Fin 3, (SStoreKey w).toNat = hashSlot (tickPre p.key p.hi) off.val ∧
      tickStoreKind false off w) ∨
    (∃ pos : Int, (SStoreKey w).toNat = hashSlot (bitmapPre p.key pos) 0 ∧ bitmapPre p.key pos ∈ H) ∨
    (SStoreKey w).toNat = (poolBase p.key + 3) % 2 ^ 256

private theorem liquidityStoreKindH_of {key : Blanc.Lift.UniswapV4.PoolManager.PoolKey}
    (width : key.InWidth) {owner : Address} {lo hi salt : U256} {H : List Bytes} {w : Frame.Run.Node}
    (store : ModifyLiquidityWriteNodeH (poolSlot (poolId key)) owner lo hi salt H w) :
    LiquidityStoreKindH (toPos key.toV4 owner lo hi salt) H w := by
  have base : poolSlot (poolId key) = liftBase key.toV4 := by rw [liftBase, ofV4_toV4 width]
  unfold ModifyLiquidityWriteNodeH at store
  rw [base] at store
  rcases store with ⟨off, written⟩ | ⟨off, written, kind⟩ | ⟨off, written, kind⟩ |
      ⟨wp, written, hashed⟩ | written
  · exact .inl ⟨off.val, off.isLt, (congrArg U256.toNat written).trans (positionWord_eq _ _ _ _ _ _)⟩
  · exact .inr (.inl ⟨off, (congrArg U256.toNat written).trans (tickWord_eq _ _ _), kind⟩)
  · exact .inr (.inr (.inl ⟨off, (congrArg U256.toNat written).trans (tickWord_eq _ _ _), kind⟩))
  · refine .inr (.inr (.inr (.inl
      ⟨wp.toInt, (congrArg U256.toNat written).trans (tickBitmapSlot_eq _ _), ?_⟩)))
    show bitmapPre key.toV4 wp.toInt ∈ H
    rw [bitmapPre_toInt]
    exact hashed
  · exact .inr (.inr (.inr (.inr ((congrArg U256.toNat written).trans (poolLiquiditySlot_eq _)))))

private theorem liquidity_store_kindH {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : calldataSelector F.start.context.calldata = selModifyLiquidity) {w : Frame.Run.Node}
    (member : w ∈ Frame.Run.spine F.run) (store : IsSStoreNode w) :
    LiquidityStoreKindH (liquidityPos F) (frameHashes F) w := by
  have entry := managerSelectorWord_of_selector (by decide) (sel.trans selModifyLiquidity_eq)
  obtain ⟨_, call, _⟩ := manager_modifyLiquidity_input frame finished sized entry
  have key : V4.calldataKey F.start.context.calldata 0 = (liquidityInputKey F.start.context.calldata).toV4 :=
    calldataKey_eq_toV4 ⟨call.2.2.1, call.2.2.2.1, call.2.2.2.2.1, call.2.2.2.2.2.1, call.2.2.2.2.2.2.1⟩
  rcases F with ⟨r, out, run⟩
  rcases out with _ | ⟨o, st⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at finished
  have code := frame.code.trans code_eq_managerCode.symm
  have stops : Stops (.finished o st) := trivial
  have width := modifyLiquidity_spine_inWidth code frame.entered.pc stops frame.entered.stack call run w member store
  have kind := modifyLiquidity_spine_store_kinds code frame.entered.pc stops frame.noStateGas
    frame.entered.stack call run w member store
  unfold liquidityPos frameKey
  rw [key]
  exact liquidityStoreKindH_of width kind

/-- A matching store to a separated tick gross-liquidity word either packs that tick's update
or starts its clear with a zero value. -/
theorem liquidity_store_tickGross_kind {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : calldataSelector F.start.context.calldata = selModifyLiquidity) {w : Frame.Run.Node}
    (member : w ∈ Frame.Run.spine F.run) (store : IsSStoreNode w) {T : List Bytes}
    (apart : PreApart T) (includes : ∀ pre ∈ frameHashes F, pre ∈ T)
    (sourcePool : poolPre (liquidityPos F).key ∈ T) (sourcePosition : positionPre (liquidityPos F) ∈ T)
    (sourceLower : tickPre (liquidityPos F).key (liquidityPos F).lo ∈ T)
    (sourceUpper : tickPre (liquidityPos F).key (liquidityPos F).hi ∈ T)
    (sourceDistinct : tickPre (liquidityPos F).key (liquidityPos F).lo ≠
      tickPre (liquidityPos F).key (liquidityPos F).hi)
    {key : PoolKey} {t : Int} (pool : poolPre key ∈ T) (tracked : tickPre key t ∈ T)
    (matched : (SStoreKey w).toNat = hashSlot (tickPre key t) 0) :
    (if tickPre (liquidityPos F).key (liquidityPos F).lo = tickPre key t then tickPackedLower w
      else tickPackedUpper w) = true ∨
    (SStoreVal w = 0 ∧ ∃ i, (i = 163 ∨ i = 168) ∧ SFunc.RunSpine cert w (clearTickStoreTree i) none) := by
  have sameSlot {pre : Bytes} {off : Nat} (seen : pre ∈ T) (small : off < 8)
      (written : (SStoreKey w).toNat = hashSlot pre off) : pre = tickPre key t ∧ off = 0 :=
    apart.1 _ seen _ tracked off (mem_slotOffsets small) 0 (mem_slotOffsets (by decide))
      (written.symm.trans matched)
  have laneDiff {i : Nat} (small : i < 8) (different : i ≠ 4) :
      hashSlot (poolPre (liquidityPos F).key) i ≠ hashSlot (poolPre key) 4 := fun eq =>
    different ((apart.1 _ sourcePool _ pool i (mem_slotOffsets small)
      4 (mem_slotOffsets (by decide)) eq).2)
  rcases liquidity_store_kindH frame finished sized sel member store with
    ⟨j, small, written⟩ | ⟨off, written, kind⟩ | ⟨off, written, kind⟩ |
    ⟨pos, written, hashed⟩ | written
  · have bases := congrArg (fun pre => wordAt pre 1) (sameSlot sourcePosition (by omega) written).1
    rw [preBase_positionPre, preBase_tickPre] at bases
    exact (laneDiff (by decide) (by decide) bases).elim
  · obtain ⟨lower, zero⟩ := sameSlot sourceLower (by have := off.isLt; omega) written
    rw [ite_eq_left lower]
    rcases kind with elsewhere | packed | ⟨zeroVal, clears⟩
    · exact (elsewhere zero).elim
    · exact .inl packed
    · exact .inr ⟨zeroVal, 163, .inl rfl, clears⟩
  · obtain ⟨upper, zero⟩ := sameSlot sourceUpper (by have := off.isLt; omega) written
    rw [ite_eq_right (fun lower => sourceDistinct (lower.trans upper.symm))]
    rcases kind with elsewhere | packed | ⟨zeroVal, clears⟩
    · exact (elsewhere zero).elim
    · exact .inl packed
    · exact .inr ⟨zeroVal, 168, .inr rfl, clears⟩
  · have bases := congrArg (fun pre => wordAt pre 1)
      (sameSlot (includes _ hashed) (by decide) written).1
    rw [preBase_bitmapPre, preBase_tickPre] at bases
    exact (laneDiff (by decide) (by decide) bases).elim
  · rw [Blanc.V4.Proof.poolBase_add] at written
    have bases := congrArg (fun pre => wordAt pre 1) (sameSlot sourcePool (by decide) written).1
    rw [preBase_poolPre, preBase_tickPre] at bases
    exact (apart.2 _ pool 4 (mem_slotOffsets (by decide)) 6 (by decide) bases.symm).elim

/-- The position and both ticks of the decoded liquidity change have their actual
mapping preimages on the spine up through its body boundary. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.LiquidityJoinAtB.tickRecordPreimages
    {F ne nf nj m : Frame.Run.Node} {r : Nat} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (J : LiquidityJoinAtB F ne nf nj (frameKey F) (liquidityInputParams F.start.context.calldata)
      r off len liq c0 c1 x y z pd Wf Wc)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true) :
    positionPre (liquidityPos F) ∈ segPreN F m ∧
      tickPre (frameKey F) (liquidityPos F).lo ∈ segPreN F m ∧
      tickPre (frameKey F) (liquidityPos F).hi ∈ segPreN F m := by
  let p := liquidityInputParams F.start.context.calldata
  obtain ⟨_, _, _, body⟩ := J.body
  have low := body.low
  have high := body.high
  have order := body.order
  change -(887272 : Int) ≤ p.tickLower.toInt at low
  change p.tickUpper.toInt ≤ 887272 at high
  change p.tickLower.toInt < p.tickUpper.toInt at order
  have low : -(887272 : Int) ≤ p.tickLower.toInt := body.low
  have high : p.tickUpper.toInt ≤ 887272 := body.high
  have order : p.tickLower.toInt < p.tickUpper.toInt := body.order
  have lo : (tickOf p.tickLower).val = p.tickLower.toInt :=
    tickOf_val_of_range (by omega) (by omega)
  have hi : (tickOf p.tickUpper).val = p.tickUpper.toInt :=
    tickOf_val_of_range (by omega) (by omega)
  obtain ⟨lower, upperIfZero, _⟩ := body.tickLookup member bound
  refine ⟨?_, ?_, ?_⟩
  · unfold liquidityPos
    rw [positionPre_toPos_eq]
    exact J.record.slotHashed.mem_segPreN member bound
  · change tickPre (frameKey F) (tickOf p.tickLower).val ∈ segPreN F m
    rw [lo]
    exact lower
  · change tickPre (frameKey F) (tickOf p.tickUpper).val ∈ segPreN F m
    rw [hi]
    by_cases zero : p.liquidityDelta = 0
    · exact upperIfZero zero
    · obtain ⟨_, _, _, gross⟩ := body.lowerGross member bound zero
      exact (gross.upperGross body.manager body.low body.order body.high member bound).1

/-- A successful liquidity frame reaches the body from its entry or after the before hook.
Both walks use the same calldata and retain the body boundary on the original spine. -/
theorem manager_modifyLiquidity_body_at_finish {F : Frame.Run.Node}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) :
    ∃ R last n0 r off len,
      R ∈ Frame.Run.spine F.run ∧ R.start.context = F.start.context ∧
      last ∈ Frame.Run.spine R.run ∧ IsFinishNode last = true ∧
      poolPre (frameKey F) ∈ frameHashes F ∧ LiquidityBodyAt R n0 r off len := by
  obtain ⟨last, lastAt, final⟩ := spine_last_finish F.run finished
  have member : last ∈ Frame.Run.spine F.run :=
    List.mem_of_getElem? (by rwa [← List.getLast?_eq_getElem?])
  have bound : (IsCallNode last || IsFinishNode last) = true := by rw [final, Bool.or_true]
  obtain ⟨_, base, _, route⟩ :=
    manager_modifyLiquidity_firstChild frame finished sized sel member bound
  have baseHash : poolPre (frameKey F) ∈ frameHashes F :=
    List.filterMap_subset _ (List.take_subset _ _) base
  rcases route with skipped | ⟨other, enabled, child⟩
  · obtain ⟨n0, off, len, B⟩ := manager_modifyLiquidity_body frame finished sized sel member bound skipped.1
    exact ⟨F, last, n0, 0x1c0, off, len, spine_self_mem _, rfl, member, final, baseHash, B⟩
  · obtain ⟨site, _, first, toSite, siteCall, _⟩ := child
    obtain ⟨R, next, ctx, n1, x, y, len, off, mem, path, run, cx, world, small, stack, decoded, pool, free⟩ :=
      manager_modifyLiquidity_resume frame finished sized sel other enabled first
    have siteF : site ∈ Frame.Run.spine F.run := toSite.suffix.subset (spine_self_mem _)
    have lastR : last ∈ Frame.Run.spine R.run := by
      have inSite := toSite.boundary member bound
      rw [spine_of_parentNext_some next, List.mem_cons] at inSite
      exact inSite.resolve_left fun same => by
        subst same
        obtain ⟨_, impossible⟩ := isCallNode_getOp siteCall
        obtain ⟨op, hop⟩ := isFinishNode_getOp final
        rw [hop] at impossible
        cases impossible
    have inFrame : R ∈ Frame.Run.spine F.run :=
      mem_spine_trans siteF (by rw [spine_of_parentNext_some next]; exact List.mem_cons_of_mem _ (spine_self_mem _))
    obtain ⟨_, low, high, _⟩ := manager_modifyLiquidity_parameters frame finished sized sel
    have key : frameKey R = frameKey F := by unfold frameKey; rw [ctx]
    obtain ⟨n0, offBody, lenBody, B⟩ := LiquidityBodyAt.ofEntry (F := R) (m := last) path run (cx.trans ctx.symm)
      world small (by rw [key]; exact stack) (by rw [ctx]; exact decoded) (by rw [ctx]; exact pool)
      free (by rw [ctx]; exact eq_of_beq frame.runsAs) (by rw [ctx]; exact low)
      (by rw [ctx]; exact high) lastR bound
    exact ⟨R, last, n0, _, offBody, lenBody, inFrame, ctx, lastR, final, baseHash, B⟩
/-- The decoded pool, position and ordered tick records have preimages on the actual frame spine. -/
theorem manager_modifyLiquidity_tickSeeds {F : Frame.Run.Node}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) :
    ∃ p : Pos, p = liquidityPos F ∧ poolPre p.key ∈ frameHashes F ∧
      positionPre p ∈ frameHashes F ∧ tickPre p.key p.lo ∈ frameHashes F ∧
      tickPre p.key p.hi ∈ frameHashes F ∧ tickPre p.key p.lo ≠ tickPre p.key p.hi := by
  obtain ⟨R, last, _, _, _, _, seen, ctx, lastR, final, base, B⟩ :=
    manager_modifyLiquidity_body_at_finish frame finished sized sel
  have bound : (IsCallNode last || IsFinishNode last) = true := by rw [final, Bool.or_true]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, J⟩ := B.join lastR bound
  have pEq : liquidityPos R = liquidityPos F := by unfold liquidityPos frameKey; rw [ctx]
  have allHashes : ∀ x ∈ segPreN R last, x ∈ frameHashes F := by
    intro x hashed
    obtain ⟨node, member, hash⟩ := List.mem_filterMap.mp hashed
    exact List.mem_filterMap.mpr ⟨node, mem_spine_trans seen (List.mem_of_mem_take member), hash⟩
  obtain ⟨pos, lo, hi⟩ := J.tickRecordPreimages lastR bound
  let p := liquidityInputParams R.start.context.calldata
  have low := B.low
  have high := B.high
  have order := B.order
  change -(887272 : Int) ≤ p.tickLower.toInt at low
  change p.tickUpper.toInt ≤ 887272 at high
  change p.tickLower.toInt < p.tickUpper.toInt at order
  have loWord : (liquidityPos R).lo.val = p.tickLower.toInt :=
    tickOf_val_of_range (x := p.tickLower) (by norm_num only; omega) (by norm_num only; omega)
  have hiWord : (liquidityPos R).hi.val = p.tickUpper.toInt :=
    tickOf_val_of_range (x := p.tickUpper) (by norm_num only; omega) (by norm_num only; omega)
  have distinct : tickPre (liquidityPos R).key (liquidityPos R).lo ≠
      tickPre (liquidityPos R).key (liquidityPos R).hi :=
    tickPre_ne_of_ne (liquidityPos R).lo.property (liquidityPos R).hi.property (by rw [loWord, hiWord]; omega)
  refine ⟨liquidityPos R, pEq, ?_, ?_, ?_, ?_, distinct⟩
  · rw [pEq]; exact base
  · exact allHashes _ pos
  · exact allHashes _ lo
  · exact allHashes _ hi

private theorem eq_of_countP_le_one {α : Type*} {pred : α → Bool} {nodes : List α} {x y : α}
    (count : nodes.countP pred ≤ 1) (xMem : x ∈ nodes) (yMem : y ∈ nodes)
    (xMarked : pred x = true) (yMarked : pred y = true) : x = y := by
  have xSeen := List.mem_filter.mpr ⟨xMem, xMarked⟩
  have ySeen := List.mem_filter.mpr ⟨yMem, yMarked⟩
  rw [List.countP_eq_length_filter] at count
  generalize nodes.filter pred = selected at count xSeen ySeen
  rcases selected with _ | ⟨z, rest⟩
  · exact (List.not_mem_nil xSeen).elim
  · have empty : rest = [] := by
      apply List.length_eq_zero_iff.mp
      rw [List.length_cons] at count
      omega
    subst rest
    exact (List.mem_singleton.mp xSeen).trans (List.mem_singleton.mp ySeen).symm

/-- If the endpoints carry gross liquidity, a matching tick clear would contradict the
endpoint observation. The remaining packed write can occur only once. -/
theorem modifyLiquidity_tickGross_positive_of_stores {F n m : Frame.Run.Node}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (selector : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (finish : SegEndN n m) (start : n ∈ Frame.Run.spine F.run)
    (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    {key : V4.PoolKey} {t : Int} (lower : Bool)
    (classify : ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w →
      (SStoreKey w).toNat = hashSlot (tickPre key t) 0 →
      (if lower then tickPackedLower w else tickPackedUpper w) = true ∨
        (SStoreVal w = 0 ∧ ∃ i, (i = 163 ∨ i = 168) ∧ SFunc.RunSpine cert w (clearTickStoreTree i) none))
    (initial : 0 < (tickInfo (nodeWorldN n) key t).liquidityGross)
    (final : 0 < (tickInfo (nodeWorldN m) key t).liquidityGross) :
    ∀ w ∈ segNodes n m, 0 < (tickInfo (nodeWorldN w) key t).liquidityGross := by
  let slot := hashSlot (tickPre key t) 0
  let readGross := fun word : U256 => bits word.toNat 0 128
  let packed := fun w => if lower then tickPackedLower w else tickPackedUpper w
  have inFrame {w : Frame.Run.Node} (member : w ∈ segNodes n m) : w ∈ Frame.Run.spine F.run :=
    mem_spine_trans start (List.mem_of_mem_take member)
  have storeKind {w : Frame.Run.Node} (member : w ∈ segNodes n m)
      (store : IsSStoreNode w) (same : SStoreKey w = slot.toU256) :=
    classify w (inFrame member) store (by rw [same, U256.toNat_toU256_of_lt (hashSlot_lt _ _)])
  have noPackAfter {w u : Frame.Run.Node} {i : Nat} (clear : i = 163 ∨ i = 168)
      (run : SFunc.RunSpine cert w (clearTickStoreTree i) none) (after : u ∈ Frame.Run.spine w.run) :
      packed u = false := by
    obtain ⟨lo, hi⟩ := clearTickStore_noPack clear run after
    cases lower <;> assumption
  have everyPack {w : Frame.Run.Node} (member : w ∈ segNodes n m) (ne : w ≠ m)
      (store : IsSStoreNode w) (recipient : w.start.context.recipient = manager)
      (same : SStoreKey w = slot.toU256) : packed w = true := by
    rcases storeKind member store same with packed | ⟨zero, i, clear, run⟩
    · exact packed
    · have endZero := segment_storage_invariant_after_store finish
        (P := fun word => readGross word = 0) code member ne store recipient same
        (by rw [zero]; rfl) (by
          intro u inSeg after _ store _ same
          rcases storeKind inSeg store same with p | ⟨z, _⟩
          · exact (Bool.noConfusion (p.symm.trans (noPackAfter clear run after)))
          · rw [z]; rfl)
      exact (Nat.ne_of_gt final endZero).elim
  have packUnique {u v : Frame.Run.Node} (uMem : u ∈ Frame.Run.spine F.run)
      (vMem : v ∈ Frame.Run.spine F.run) (uPack : packed u = true) (vPack : packed v = true) : u = v := by
    cases lower
    · exact eq_of_countP_le_one (modifyLiquidity_upperPack_count frame finished sized selector)
        uMem vMem (storeFollowedBy_of_tickStoreFollows uPack) (storeFollowedBy_of_tickStoreFollows vPack)
    · exact eq_of_countP_le_one (modifyLiquidity_lowerPack_count frame finished sized selector)
        uMem vMem (storeFollowedBy_of_tickStoreFollows uPack) (storeFollowedBy_of_tickStoreFollows vPack)
  have consensus : ∃ value, ∀ w ∈ segNodes n m, w ≠ m → IsSStoreNode w →
      w.start.context.recipient = manager → SStoreKey w = slot.toU256 →
      readGross (SStoreVal w) = value := by
    by_cases any : ∃ w ∈ segNodes n m, w ≠ m ∧ IsSStoreNode w ∧
        w.start.context.recipient = manager ∧ SStoreKey w = slot.toU256
    · obtain ⟨w, member, ne, store, recipient, same⟩ := any
      refine ⟨readGross (SStoreVal w), fun u inSeg neU storeU recipientU sameU => ?_⟩
      rw [packUnique (inFrame inSeg) (inFrame member) (everyPack inSeg neU storeU recipientU sameU)
        (everyPack member ne store recipient same)]
    · exact ⟨0, fun w member ne store recipient same => (any ⟨w, member, ne, store, recipient, same⟩).elim⟩
  obtain ⟨value, writes⟩ := consensus
  intro w inside
  rcases segment_storage_observation_eq_start_or_end finish readGross value code writes w inside with h | h
  · change 0 < readGross ((w.start.state.world.state.get manager).storage.get slot.toU256)
    rw [h]
    exact initial
  · change 0 < readGross ((w.start.state.world.state.get manager).storage.get slot.toU256)
    rw [h]
    exact final

end Blanc.V4.Proof
