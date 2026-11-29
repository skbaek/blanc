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
      ClearAt V4.manager pool (liquidityFlipWord (sget F.start.state.world V4.manager
        (keccakBytes (V4.tickPre pool p.tickLower.toInt))) gross) p.tickLower Wf Wl ∧
      ClearAt V4.manager pool (liquidityFlipWord (sget nU.start.state.world V4.manager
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
  intro key p
  obtain ⟨_, _, _, cast, low, order, high, _⟩ :=
    manager_modifyLiquidity_position_withoutBefore frame finish sized entry member bound skip
  change -(887272 : Int) ≤ p.tickLower.toInt at low
  change p.tickLower.toInt < p.tickUpper.toInt at order
  change p.tickUpper.toInt ≤ 887272 at high
  have fits := (Blanc.CL.toInt128_some cast).2
  have manager := eq_of_beq frame.runsAs
  obtain ⟨ne, nf, off, len, liq, rec, zeroW, written⟩ :=
    manager_modifyLiquidity_position frame finish sized entry member bound skip
  obtain ⟨base, -, -⟩ := rec.entry.words rfl
  let M := nf.start.state.memory
  have baseF : M.wordAt 0x80 = liftBase key :=
    (Memory.wordAt_eq_of_agreeOn_off rec.memory (by decide) (by decide)).trans base
  have pow23 : (2 : Int) ^ 23 = 8388608 := by decide
  let G := ∃ ne nf nj off len liq c0 c1 x y z pd Wf Wc, LiquidityJoinAt F ne nf nj key p off len liq c0 c1 x y z pd Wf Wc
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
        TicksWrittenAt F nU ne key p gross net grossU netU off len Wi W2 W3 ∧
        (p.liquidityDelta.toInt < 0 → ∃ Wl,
          ClearAt V4.manager key (liquidityFlipWord (sget F.start.state.world V4.manager
            (keccakBytes (V4.tickPre key p.tickLower.toInt))) gross) p.tickLower n1.start.state.world Wl ∧
          ClearAt V4.manager key (liquidityFlipWord (sget nU.start.state.world V4.manager
            (keccakBytes (V4.tickPre key p.tickUpper.toInt))) grossU) p.tickUpper Wl Wc))
      (kept' : ¬ p.liquidityDelta.toInt < 0 → Wc = n1.start.state.world) : SwapInputWalk F m G n none := by
    refine liquidity_amounts_walk hs hc hst hm hw ?_
    intro nj x y z pd run cx st mem amounts pre _ _ _
    have b128 : N.wordAt 128 = liftBase key :=
      (Memory.wordAt_eq_of_agreeOn_off (agree 0x100) (by decide) (by decide)).trans baseF
    rw [b128, manager] at amounts
    exact ⟨ne, nf, nj, off, len, liq, c0, c1, x, y, z, pd, n1.start.state.world, Wc, rec, pre, run, cx, st,
      fun hi => Memory.agreeOn_of_byteEq_left mem (agree hi), feesAt, zeroW, written', kept', amounts, rfl,
      skip⟩
  cases neg
  · refine amountsFrom run cx st mem rfl (fun _ => Memory.agreeOn_of_byteEq (Memory.ByteEq.refl M)) ?_ (fun _ => rfl)
    intro change
    obtain ⟨nU, gross, net, grossU, netU, Wi, W2, W3, tw⟩ := written change
    exact ⟨nU, gross, net, grossU, netU, Wi, W2, W3, tw, fun lt => absurd (negIff.mpr lt) (by decide)⟩
  · have neg := negIff.mp rfl
    refine liquidity_clear_walk run cx st mem rfl baseF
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

end Blanc.Lift.UniswapV4.PoolManager
