import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityAmounts
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityClear

/-!
# The deployed `modifyLiquidity` body up to the delta join

`manager_modifyLiquidity_join` composes the walks of a public liquidity change that skips the
before hook: tick writes and bitmap flips (`TicksWrittenAt`), the position record and its
liquidity step (`PositionRecordAt`), the fees owed (`FeesOwedAt`), on a negative change the
clearing of flipped ticks (`ClearAt`), and the principal amounts with the in-range pool liquidity
update (`AmountsAt`), up to the delta join `t_179e_c21`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- The state at the delta join `t_179e_c21`, with the world footprint from the shared entry
`ne`: the position record step to `nf`'s world, the fees owed to `Wf`, on a negative change the
two conditional tick clears to `Wc` (otherwise `Wc = Wf`), and the principal amounts with the pool
liquidity update to `nj`'s world. The change is the calldata's, and the frame skips the before hook. -/
structure LiquidityJoinAt (F ne nf nj : Frame.Run.Node) (pool : V4.PoolKey) (p : ModifyLiquidityParams)
    (off len liq c0 c1 x y z pd : U256) (Wf Wc : World) : Prop where
  record : PositionRecordAt F ne nf pool p off len liq
  path : QuietPrefix F nj
  run : SFunc.RunSpine cert nj t_179e_c21 none
  context : nj.start.context = F.start.context
  stack : nj.start.state.stack = x :: y :: z :: pd :: amountsTail (keccakBytes pool.idPre) (feesDeltaWord c0 c1) off len
  memory : ∀ hi, nj.start.state.memory.AgreeOn 0x40 hi nf.start.state.memory
  fees : let W := ne.start.state.world
         FeesOwedAt V4.manager (positionSlot (liftBase pool) F.start.context.caller p.tickLower p.tickUpper p.salt)
           ((sget W V4.manager (positionSlot (liftBase pool) F.start.context.caller p.tickLower p.tickUpper p.salt)).and
             mask128W)
           (insideWord W V4.manager (liftBase pool) p.tickLower p.tickUpper (Bytes.toU256 [1]))
           (insideWord W V4.manager (liftBase pool) p.tickLower p.tickUpper (Bytes.toU256 [2])) c0 c1
           nf.start.state.world Wf
  zeroWorld : p.liquidityDelta = 0 → ne.start.state.world = F.start.state.world
  written : p.liquidityDelta ≠ 0 → ∃ nU gross net grossU netU Wi W2 W3,
    TicksWrittenAt F nU ne pool p gross net grossU netU off len Wi W2 W3 ∧
    (p.liquidityDelta.toInt < 0 → ∃ Wl,
      ClearAtPrefix F V4.manager pool (liquidityFlipWord (sget F.start.state.world V4.manager
        (keccakBytes (V4.tickPre pool p.tickLower.toInt))) gross) p.tickLower Wf Wl ∧
      ClearAtPrefix F V4.manager pool (liquidityFlipWord (sget nU.start.state.world V4.manager
        (keccakBytes (V4.tickPre pool p.tickUpper.toInt))) grossU) p.tickUpper Wl Wc)
  kept : ¬ p.liquidityDelta.toInt < 0 → Wc = Wf
  amounts : AmountsAt V4.manager (liftBase pool) p.tickLower p.tickUpper p.liquidityDelta pd Wc nj.start.state.world
  params : p = liquidityInputParams F.start.context.calldata
  skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
    (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0

/-- On a nonzero change, the tick-clearing flags in the temporary record are the two flip flags. -/
theorem TicksWrittenAt.flags {F nU ne nf : Frame.Run.Node} {pool : V4.PoolKey} {p : ModifyLiquidityParams}
    {gross net grossU netU off len : U256} {Wi W2 W3 : World}
    (h : TicksWrittenAt F nU ne pool p gross net grossU netU off len Wi W2 W3)
    (agree : nf.start.state.memory.AgreeOn 0x40 0x300 ne.start.state.memory) :
    nf.start.state.memory.wordAt 0x280 = liquidityFlipWord (sget F.start.state.world V4.manager
        (keccakBytes (V4.tickPre pool p.tickLower.toInt))) gross ∧
      nf.start.state.memory.wordAt 0x2c0 = liquidityFlipWord (sget nU.start.state.world V4.manager
        (keccakBytes (V4.tickPre pool p.tickUpper.toInt))) grossU := by
  have both := agree.trans h.memory
  refine ⟨?_, ?_⟩ <;> rw [Memory.wordAt_eq_of_agreeOn_off both (by decide) (by decide)]
  · iterate 2 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
    exact h.upper.flipLower
  · exact Memory.wordAt_write_self _ _ _

/-- `LiquidityJoinAt` for a record at base `r`, without the skipped-before-hook condition: the
state at the delta join from a start node `F` (the frame entry, or the node resuming after the
before hook), with the position body's tick lookup node it was reached from (`body`). -/
structure LiquidityJoinAtB (F ne nf nj : Frame.Run.Node) (pool : V4.PoolKey) (p : ModifyLiquidityParams) (r : Nat)
    (off len liq c0 c1 x y z pd : U256) (Wf Wc : World) : Prop where
  record : PositionRecordAtB F ne nf pool p r off len liq
  path : QuietPrefix F nj
  run : SFunc.RunSpine cert nj t_179e_c21 none
  context : nj.start.context = F.start.context
  stack : nj.start.state.stack = x :: y :: z :: pd :: amountsTail (keccakBytes pool.idPre) (feesDeltaWord c0 c1) off len
  memory : ∀ hi, nj.start.state.memory.AgreeOn 0x40 hi nf.start.state.memory
  fees : let W := ne.start.state.world
         FeesOwedAt V4.manager (positionSlot (liftBase pool) F.start.context.caller p.tickLower p.tickUpper p.salt)
           ((sget W V4.manager (positionSlot (liftBase pool) F.start.context.caller p.tickLower p.tickUpper p.salt)).and
             mask128W)
           (insideWord W V4.manager (liftBase pool) p.tickLower p.tickUpper (Bytes.toU256 [1]))
           (insideWord W V4.manager (liftBase pool) p.tickLower p.tickUpper (Bytes.toU256 [2])) c0 c1
           nf.start.state.world Wf
  zeroWorld : p.liquidityDelta = 0 → ne.start.state.world = F.start.state.world
  written : p.liquidityDelta ≠ 0 → ∃ nU gross net grossU netU Wi W2 W3,
    TicksWrittenAtB F nU ne pool p r gross net grossU netU off len Wi W2 W3 ∧
    (p.liquidityDelta.toInt < 0 → ∃ Wl,
      ClearAtPrefix F V4.manager pool (liquidityFlipWord (sget F.start.state.world V4.manager
        (keccakBytes (V4.tickPre pool p.tickLower.toInt))) gross) p.tickLower Wf Wl ∧
      ClearAtPrefix F V4.manager pool (liquidityFlipWord (sget nU.start.state.world V4.manager
        (keccakBytes (V4.tickPre pool p.tickUpper.toInt))) grossU) p.tickUpper Wl Wc)
  kept : ¬ p.liquidityDelta.toInt < 0 → Wc = Wf
  amounts : AmountsAt V4.manager (liftBase pool) p.tickLower p.tickUpper p.liquidityDelta pd Wc nj.start.state.world
  params : p = liquidityInputParams F.start.context.calldata
  body : ∃ n0 off' len', LiquidityBodyAt F n0 r off' len'

/-- At the base `0x1c0`, with the skipped-before-hook condition, the generic join is the join. -/
theorem LiquidityJoinAtB.toOld {F ne nf nj : Frame.Run.Node} {pool : V4.PoolKey} {p : ModifyLiquidityParams}
    {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (h : LiquidityJoinAtB F ne nf nj pool p 0x1c0 off len liq c0 c1 x y z pd Wf Wc)
    (skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0) :
    LiquidityJoinAt F ne nf nj pool p off len liq c0 c1 x y z pd Wf Wc :=
  ⟨h.record.toOld, h.path, h.run, h.context, h.stack, h.memory, h.fees, h.zeroWorld,
    fun change => (h.written change).imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ =>
      .imp fun _ => .imp fun _ => .imp fun _ => .imp_left TicksWrittenAtB.toOld,
    h.kept, h.amounts, h.params, skip⟩

/-- The decoded calldata record at `0x1c0` is a record at base `0x1c0`. -/
theorem LiquidityRecordAt.ofOld {F : Frame.Run.Node} {p : ModifyLiquidityParams} {N : Memory}
    (h : ∃ keyMem, SwapInputKey F.start.context.calldata keyMem ∧ N.AgreeOn 0x80 0x280
      (positionInputMemory (liquidityPoolMemory keyMem F.start.context.calldata) (Nat.toU256 0x1c0)
        F.start.context.caller p.tickLower p.tickUpper p.liquidityDelta (calldataWord F.start.context.calldata 100) p.salt)) :
    LiquidityRecordAt F p 0x1c0 N := by
  obtain ⟨keyMem, decoded, agree⟩ := h
  exact ⟨by decide, by decide, keyMem, _, decoded, fun _ _ _ => rfl, agree⟩

theorem UpperTickGrossAt.toB {F nd : Frame.Run.Node} {pool : V4.PoolKey} {p : ModifyLiquidityParams}
    {gross net grossU off len : U256} (h : UpperTickGrossAt F nd pool p gross net grossU off len) :
    UpperTickGrossAtB F nd pool p 0x1c0 gross net grossU off len :=
  ⟨h.lower, h.run, h.add, h.amountFits, h.length, h.stack, h.flipLower, h.grossLower,
    LiquidityRecordAt.ofOld h.positionMemory, h.free, by decide⟩

theorem TicksWrittenAt.toB {F nU nd : Frame.Run.Node} {pool : V4.PoolKey} {p : ModifyLiquidityParams}
    {gross net grossU netU off len : U256} {Wi W2 W3 : World}
    (h : TicksWrittenAt F nU nd pool p gross net grossU netU off len Wi W2 W3) :
    TicksWrittenAtB F nU nd pool p 0x1c0 gross net grossU netU off len Wi W2 W3 :=
  ⟨h.upper.toB, h.path, h.run, h.context, h.stack, h.outside, h.netSub, h.netFits, h.storeSite, h.stored, h.storeKeeps, h.cap,
    h.lowerFlip, h.upperFlip, h.memory, h.free, h.lowerHashed, h.upperHashed⟩

theorem InsideEntryAt.toB {F nd : Frame.Run.Node} {pool : V4.PoolKey} {p : ModifyLiquidityParams} {off len : U256}
    (h : InsideEntryAt F nd pool p off len) : InsideEntryAtB F nd pool p 0x1c0 off len :=
  ⟨h.path, h.run, h.context, h.stack, h.free, LiquidityRecordAt.ofOld h.positionMemory, by decide, h.length⟩

theorem PositionRecordAt.toB {F ne nd : Frame.Run.Node} {pool : V4.PoolKey} {p : ModifyLiquidityParams}
    {off len liq : U256} (h : PositionRecordAt F ne nd pool p off len liq) :
    PositionRecordAtB F ne nd pool p 0x1c0 off len liq :=
  ⟨h.entry.toB, h.path, h.run, h.context, h.stack, h.memory, h.liquidity, h.keyHashed, h.slotHashed⟩

/-- The join is the generic join at the base `0x1c0`, given the body node it was reached from. -/
theorem LiquidityJoinAt.toB {F ne nf nj : Frame.Run.Node} {pool : V4.PoolKey} {p : ModifyLiquidityParams}
    {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (h : LiquidityJoinAt F ne nf nj pool p off len liq c0 c1 x y z pd Wf Wc)
    (body : ∃ n0 off' len', LiquidityBodyAt F n0 0x1c0 off' len') :
    LiquidityJoinAtB F ne nf nj pool p 0x1c0 off len liq c0 c1 x y z pd Wf Wc :=
  ⟨h.record.toB, h.path, h.run, h.context, h.stack, h.memory, h.fees, h.zeroWorld,
    fun change => (h.written change).imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ =>
      .imp fun _ => .imp fun _ => .imp fun _ => .imp_left TicksWrittenAt.toB,
    h.kept, h.amounts, h.params, body⟩

/-- On a nonzero change at a record base `r`, the tick-clearing flags in the temporary record are
the two flip flags. -/
theorem TicksWrittenAtB.flags {F nU ne nf : Frame.Run.Node} {pool : V4.PoolKey} {p : ModifyLiquidityParams} {r : Nat}
    {gross net grossU netU off len : U256} {Wi W2 W3 : World}
    (h : TicksWrittenAtB F nU ne pool p r gross net grossU netU off len Wi W2 W3)
    (agree : nf.start.state.memory.AgreeOn 0x40 (r + 0xc0 + 0x80) ne.start.state.memory) :
    nf.start.state.memory.wordAt (r + 0xc0) = liquidityFlipWord (sget F.start.state.world V4.manager
        (keccakBytes (V4.tickPre pool p.tickLower.toInt))) gross ∧
      nf.start.state.memory.wordAt (r + 0x100) = liquidityFlipWord (sget nU.start.state.world V4.manager
        (keccakBytes (V4.tickPre pool p.tickUpper.toInt))) grossU := by
  have rlo := h.upper.positionMemory.low
  have both := agree.trans h.memory
  refine ⟨?_, ?_⟩ <;> rw [Memory.wordAt_eq_of_agreeOn_off both (by omega) (by omega)]
  · iterate 2 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega))]
    exact h.upper.flipLower
  · exact Memory.wordAt_write_self _ _ _

/-- From the body node at a record base `r`, the delta join `t_179e_c21` with its whole world
footprint. -/
theorem LiquidityBodyAt.join {F m n0 : Frame.Run.Node} {r : Nat} {off len : U256}
    (B : LiquidityBodyAt F n0 r off len)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true) :
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams F.start.context.calldata
    ∃ ne nf nj liq c0 c1 x y z pd Wf Wc, LiquidityJoinAtB F ne nf nj key p r off len liq c0 c1 x y z pd Wf Wc := by
  intro key p
  have low := B.low
  have order := B.order
  have high := B.high
  change -(887272 : Int) ≤ p.tickLower.toInt at low
  change p.tickLower.toInt < p.tickUpper.toInt at order
  change p.tickUpper.toInt ≤ 887272 at high
  have fits := (Blanc.CL.toInt128_some B.cast).2
  have manager := B.manager
  obtain ⟨ne, nf, liq, rec, zeroW, written⟩ := B.position member bound
  have rlo := rec.entry.positionMemory.low
  have rfit := rec.entry.fits
  let M := nf.start.state.memory
  have baseF : M.wordAt 0x80 = liftBase key :=
    (Memory.wordAt_eq_of_agreeOn_off rec.memory (by decide) (by omega)).trans rec.entry.positionMemory.base
  have pow23 : (2 : Int) ^ 23 = 8388608 := by decide
  let G := ∃ ne nf nj liq c0 c1 x y z pd Wf Wc, LiquidityJoinAtB F ne nf nj key p r off len liq c0 c1 x y z pd Wf Wc
  refine (?_ : SwapInputWalk F m G nf none) rec.path rec.path.suffix (rec.path.boundary member bound) bound
  refine liquidity_fees_walk rec.run rec.context rec.stack (Memory.ByteEq.refl M) rfl fits ?_
  intro n1 c0 c1 neg run cx st mem negIff feesAt
  rw [manager] at feesAt
  have amountsFrom {n : Frame.Run.Node} {X : U256} {N : Memory} {Wc : World}
      (hs : SFunc.RunSpine cert n t_1794_c20 none) (hc : n.start.context = F.start.context)
      (hst : n.start.state.stack = X :: p.tickLower :: p.tickUpper :: p.liquidityDelta :: 0 ::
        amountsTail (keccakBytes key.idPre) (feesDeltaWord c0 c1) off len)
      (hm : n.start.state.memory.ByteEq N) (hw : n.start.state.world = Wc) (agree : ∀ hi, N.AgreeOn 0x40 hi M)
      (written' : p.liquidityDelta ≠ 0 → ∃ nU gross net grossU netU Wi W2 W3,
        TicksWrittenAtB F nU ne key p r gross net grossU netU off len Wi W2 W3 ∧
        (p.liquidityDelta.toInt < 0 → ∃ Wl,
          ClearAtPrefix F V4.manager key (liquidityFlipWord (sget F.start.state.world V4.manager
            (keccakBytes (V4.tickPre key p.tickLower.toInt))) gross) p.tickLower n1.start.state.world Wl ∧
          ClearAtPrefix F V4.manager key (liquidityFlipWord (sget nU.start.state.world V4.manager
            (keccakBytes (V4.tickPre key p.tickUpper.toInt))) grossU) p.tickUpper Wl Wc))
      (kept' : ¬ p.liquidityDelta.toInt < 0 → Wc = n1.start.state.world) : SwapInputWalk F m G n none := by
    refine liquidity_amounts_walk hs hc hst hm hw ?_
    intro nj x y z pd run cx st mem amounts pre _ _ _
    have b128 : N.wordAt 128 = liftBase key :=
      (Memory.wordAt_eq_of_agreeOn_off (agree 0x100) (by decide) (by decide)).trans baseF
    rw [b128, manager] at amounts
    exact ⟨ne, nf, nj, liq, c0, c1, x, y, z, pd, n1.start.state.world, Wc, rec, pre, run, cx, st,
      fun hi => Memory.agreeOn_of_byteEq_left mem (agree hi), feesAt, zeroW, written', kept', amounts, rfl,
      n0, off, len, B⟩
  cases neg
  · refine amountsFrom run cx st mem rfl (fun _ => Memory.agreeOn_of_byteEq (Memory.ByteEq.refl M)) ?_ (fun _ => rfl)
    intro change
    obtain ⟨nU, gross, net, grossU, netU, Wi, W2, W3, tw⟩ := written change
    exact ⟨nU, gross, net, grossU, netU, Wi, W2, W3, tw, fun lt => absurd (negIff.mpr lt) (by decide)⟩
  · have neg := negIff.mp rfl
    refine liquidity_clear_walk run cx st mem rfl baseF rlo (by omega)
      (show -(2 : Int) ^ 23 ≤ p.tickLower.toInt by rw [pow23]; omega)
      (show p.tickLower.toInt < 2 ^ 23 by rw [pow23]; omega)
      (show -(2 : Int) ^ 23 ≤ p.tickUpper.toInt by rw [pow23]; omega)
      (show p.tickUpper.toInt < 2 ^ 23 by rw [pow23]; omega) ?_
    intro n2 Wl run cx st agree lower upper
    refine amountsFrom run cx st (Memory.ByteEq.refl _) rfl agree ?_ (fun h => absurd neg h)
    intro change
    obtain ⟨nU, gross, net, grossU, netU, Wi, W2, W3, tw⟩ := written change
    obtain ⟨flagL, flagU⟩ := tw.flags (nf := nf) rec.memory
    rw [manager] at lower upper
    rw [flagL] at lower
    rw [flagU] at upper
    exact ⟨nU, gross, net, grossU, netU, Wi, W2, W3, tw, fun _ => ⟨Wl, lower, upper⟩⟩

/-- A public liquidity change that skips the before hook reaches the delta join `t_179e_c21` with
its whole world footprint. -/
theorem manager_modifyLiquidity_join {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0) :
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams F.start.context.calldata
    ∃ ne nf nj off len liq c0 c1 x y z pd Wf Wc, LiquidityJoinAt F ne nf nj key p off len liq c0 c1 x y z pd Wf Wc := by
  obtain ⟨_, off, len, B⟩ := manager_modifyLiquidity_body frame finish sized entry member bound skip
  obtain ⟨ne, nf, nj, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩ := B.join member bound
  exact ⟨ne, nf, nj, off, len, liq, c0, c1, x, y, z, pd, Wf, Wc, J.toOld skip⟩

end Blanc.Lift.UniswapV4.PoolManager
