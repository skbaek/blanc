import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityJoin
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityTail

/-!
# The deployed `modifyLiquidity` from the delta join to its return, when no after hook runs

`LiquidityJoinAt.afterSkip_finish` composes the caller delta and event (`liquidity_delta_toAfter`),
the skipped after hook (`liquidity_afterSkip_walk`) and the posting tail
(`liquidityTail_posted`): from the delta join, a frame whose hook is the caller or lacks the after
flag makes no further call, posts the caller's delta (the principal plus the fees, both halves
checked `int128` sums) to the caller, and returns the caller's delta and the fees (`LiquidityPosted.returns`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- The high and the low half of the caller's delta at the join: the principal's plus the fees'. -/
abbrev joinDeltaWord (pd fees : U256) : U256 :=
  feesDeltaWord (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
      fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat)
    ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees)

/-- **From the delta join to the return, with the after hook skipped.** For a call or finish `m`
ahead of the join `nj`, when the hook word the frame holds at `0x120` is the caller or lacks the
after flag for the change at `0x180`, `m` is the frame's `RETURN`, reached with no call from the
join, and the tail posts a zero hook delta and the caller's delta `joinDeltaWord pd fees`, both of
whose halves are checked `int128` sums. The key and hook words are those of the position record's
memory. -/
theorem liquidity_join_afterSkip_finish {F nf nj m : Frame.Run.Node} {pool : V4.PoolKey}
    {off len c0 c1 x y z pd : U256} {f : Nat}
    (path : QuietPrefix F nj) (run : SFunc.RunSpine cert nj t_179e_c21 none)
    (context : nj.start.context = F.start.context)
    (stack : nj.start.state.stack = x :: y :: z :: pd :: amountsTail (keccakBytes pool.idPre) (feesDeltaWord c0 c1) off len)
    (memory : ∀ hi, nj.start.state.memory.AgreeOn 0x40 hi nf.start.state.memory)
    (freeF : nf.start.state.memory.wordAt 0x40 = Nat.toU256 f) (flo : 0x1e0 ≤ f) (fhi : f < 2 ^ 64)
    (finish : Frame.rawFinished F.exit = true) (ahead : m ∈ Frame.Run.spine nj.run)
    (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : let Mf := nf.start.state.memory
      F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W ∨
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) = 0) :
    let Mf := nf.start.state.memory
    let fees := feesDeltaWord c0 c1
    ∃ first, QuietPrefix nj first ∧ QuietPrefix nj m ∧ SFunc.RunSpine cert m (.last .return_) none ∧
      LiquidityPosted F.start.context first m nj.start.state.world (Mf.wordAt 0x120).toAddress (Mf.wordAt 0xa0)
        (Mf.wordAt 0xc0) 0 (joinDeltaWord pd fees) fees True ∧
      Blanc.CL.toInt128 (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt =
        some (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt ∧
      Blanc.CL.toInt128 ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt =
        some ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt := by
  intro Mf fees
  let M := nj.start.state.memory
  have joinMem : M.AgreeOn 0x40 f Mf := memory f
  have free : M.wordAt 0x40 = Nat.toU256 f := by
    rw [Memory.wordAt_eq_of_agreeOn_off joinMem (by decide) (by omega)]
    exact freeF
  obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F nj).mpr
    (path.suffix.subset (spine_self_mem nj))
  have finishJ : Frame.rawFinished nj.exit = true := sameExit ▸ finish
  let G := ∃ first, QuietPrefix nj first ∧ QuietPrefix nj m ∧ SFunc.RunSpine cert m (.last .return_) none ∧
      LiquidityPosted F.start.context first m nj.start.state.world (Mf.wordAt 0x120).toAddress (Mf.wordAt 0xa0)
        (Mf.wordAt 0xc0) 0 (joinDeltaWord pd fees) fees True ∧
      Blanc.CL.toInt128 (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt =
        some (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt ∧
      Blanc.CL.toInt128 ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt =
        some ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt
  have walk : SwapInputWalk nj m G nj none := by
    refine liquidity_delta_toAfterB run context stack (Memory.ByteEq.refl M) rfl free (by omega) fhi ?_
    intro nx N hs hc hst hm agree hw cast0 cast1
    have word (k : Nat) (lo : 0x40 ≤ k) (hi : k + 32 ≤ f) : N.wordAt k = Mf.wordAt k := by
      rw [Memory.wordAt_eq_of_agreeOn_off agree (by omega) hi,
        Memory.wordAt_eq_of_agreeOn_off joinMem lo hi]
    rw [show M.wordAt 0x120 = Mf.wordAt 0x120 from Memory.wordAt_eq_of_agreeOn_off joinMem (by decide) (by omega)]
      at hst
    refine liquidityAfterSkip_toFinish finishJ hs hc hst hm hw
      (by rw [word 0x180 (by decide) (by omega)]; exact skip) ?_
    intro first q qm ret posted
    replace posted := posted.weaken (ok' := True) fun _ => ⟨f, (word 0x40 (by decide) (by omega)).trans freeF, by omega⟩
    rw [word 0x120 (by decide) (by omega), word 0xa0 (by decide) (by omega),
      word 0xc0 (by decide) (by omega)] at posted
    exact ⟨first, q, qm, ret, posted, cast0, cast1⟩
  exact walk (.refl nj) List.suffix_rfl ahead bound

theorem LiquidityJoinAt.afterSkip_finish {F ne nf nj m : Frame.Run.Node} {pool : V4.PoolKey}
    {p : ModifyLiquidityParams} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (J : LiquidityJoinAt F ne nf nj pool p off len liq c0 c1 x y z pd Wf Wc)
    (finish : Frame.rawFinished F.exit = true) (ahead : m ∈ Frame.Run.spine nj.run)
    (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : let Mf := nf.start.state.memory
      F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W ∨
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) = 0) :
    let Mf := nf.start.state.memory
    let fees := feesDeltaWord c0 c1
    ∃ first, QuietPrefix nj first ∧ QuietPrefix nj m ∧ SFunc.RunSpine cert m (.last .return_) none ∧
      LiquidityPosted F.start.context first m nj.start.state.world (Mf.wordAt 0x120).toAddress (Mf.wordAt 0xa0)
        (Mf.wordAt 0xc0) 0 (joinDeltaWord pd fees) fees True ∧
      Blanc.CL.toInt128 (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt =
        some (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt ∧
      Blanc.CL.toInt128 ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt =
        some ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt :=
  liquidity_join_afterSkip_finish (f := 0x300) J.path J.run J.context J.stack J.memory
    ((Memory.wordAt_eq_of_agreeOn_off J.record.memory (by decide) (by decide)).trans J.record.entry.free)
    (by decide) (by decide) finish ahead bound skip

/-- `LiquidityJoinAt.afterSkip_finish` for a join at a record base `r`. -/
theorem LiquidityJoinAtB.afterSkip_finish {F ne nf nj m : Frame.Run.Node} {pool : V4.PoolKey}
    {p : ModifyLiquidityParams} {r : Nat} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (J : LiquidityJoinAtB F ne nf nj pool p r off len liq c0 c1 x y z pd Wf Wc)
    (finish : Frame.rawFinished F.exit = true) (ahead : m ∈ Frame.Run.spine nj.run)
    (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : let Mf := nf.start.state.memory
      F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W ∨
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) = 0) :
    let Mf := nf.start.state.memory
    let fees := feesDeltaWord c0 c1
    ∃ first, QuietPrefix nj first ∧ QuietPrefix nj m ∧ SFunc.RunSpine cert m (.last .return_) none ∧
      LiquidityPosted F.start.context first m nj.start.state.world (Mf.wordAt 0x120).toAddress (Mf.wordAt 0xa0)
        (Mf.wordAt 0xc0) 0 (joinDeltaWord pd fees) fees True ∧
      Blanc.CL.toInt128 (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt =
        some (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt ∧
      Blanc.CL.toInt128 ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt =
        some ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt :=
  liquidity_join_afterSkip_finish J.path J.run J.context J.stack J.memory
    ((Memory.wordAt_eq_of_agreeOn_off J.record.memory (by decide) (by have := J.record.entry.fits; omega)).trans
      J.record.entry.free) (by have := J.record.entry.positionMemory.low; omega) J.record.entry.fits finish ahead bound skip

end Blanc.Lift.UniswapV4.PoolManager

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift

variable {ctx : CallContext} {W : World}

private theorem accountDeltaGas_le (old signed : U256) : accountDeltaGas old signed ≤ 696 := by
  unfold accountDeltaGas accountDeltaCountGas
  split
  · decide
  · split
    · decide
    · split <;> decide

/-- The zero-delta path from the position fee calculation through the event, hook bypass,
the two caller postings, and the actual successful 64-byte return. -/
theorem positionZero_finish {s : Frame.State} {m : Memory} {G c : Nat}
    {liq in0 in1 slot pid off len up lo tp : U256} (R : Req ctx)
    (h : Sh W s [liq, in1, slot, 0x1769, 0x176f, in0, up, 0, 0, 0x140, pid, tp, off, len,
      0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0x300)
    (fits0 : (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (fits1 : (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (other : ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W)
    (nonpositive : (m.wordAt 0x180).toInt ≤ 0)
    (disabled : ((m.wordAt 0x120).and mask160W).and 0x100 = 0)
    (gas : c + 53560 ≤ G) :
    let fees := feesDeltaWord (feeMulDivWord (in0 - sget W ctx (slot + 1)) liq)
      (feeMulDivWord (in1 - sget W ctx (slot + 2)) liq)
    let delta := feesDeltaWord (fees.arithmeticShiftRight 128) (U256.signextend 0xf fees)
    let events := modifyEventMemory m
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let checkpoints := positionCheckpointWorld W ctx.recipient slot in0 in1
    let w1 := accountDeltaWorld checkpoints ctx key0 high
    let w2 := accountDeltaWorld w1 ctx key1 low
    let old0 := tget checkpoints ctx key0
    let old1 := tget w1 ctx key1
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    ∃ out G', Nonempty (Frame.Run ⟨0x173e, ctx, s⟩
        (.exit (.ok (.finished (delta.toBytes ++ fees.toBytes) out)))) ∧
      out.world = w2 ∧ G ≤ G' ∧ G' ≤ G + 48200 ∧
      out.machine.gasLeft = G' - (c + 52168 + accountDeltaGas old0 high + accountDeltaGas old1 low) := by
  intro fees delta events high low key0 key1 checkpoints w1 w2 old0 old1 guard0 guard1
  let charge := c + 52168 + accountDeltaGas old0 high + accountDeltaGas old1 low
  have eventPaid : events.size = 896 := modifyEventMemory_size paid
  have eventFree : events.wordAt 0x40 = 0x300 :=
    (modifyEventMemory_wordAt m 0x40 (by decide)).trans free
  have eventSign : (events.wordAt 0x180).toInt ≤ 0 := by
    change ((modifyEventMemory m).wordAt 0x180).toInt ≤ 0
    rw [modifyEventMemory_wordAt _ _ (by decide)]
    exact nonpositive
  have path : Reach ⟨0x173e, ctx, s⟩ (fun t => t.pc = 0x3652 ∧ t.context = ctx ∧
      ∃ G', G ≤ G' ∧ G' ≤ G + 48200 ∧
        Sh checkpoints t.state [0xa0, delta, ctx.caller.toU256, 0x1860, fees, delta, 0x40, 0x5a6bcfda]
          events G' (c + 52036)) := by
    refine positionZeroToEvent R h fits0 fits1 (by omega) fun _ G' f0 f1 lower upper owed joined => ?_
    have canonical := position_checkpoint_fees_owed W ctx slot liq in0 in1 fits0 fits1
    have f0_eq := U256.toNat_inj _ _ (Option.some.inj (owed.1.symm.trans canonical.1))
    have f1_eq := U256.toNat_inj _ _ (Option.some.inj (owed.2.1.symm.trans canonical.2.1))
    subst f0
    subst f1
    refine modifyEvent_walk R joined paid free (by omega) fun _ atHook => ?_
    refine after_removal_skip_to_post R.code R.fork atHook eventPaid other eventSign disabled
      (by omega) fun _ atPosting => ?_
    exact Reach.here ⟨rfl, rfl, G', lower, upper,
      atPosting.regas (G' := G') (c' := c + 52036) (by omega) (by omega)⟩
  obtain ⟨⟨pc, actual, state⟩, ⟨beforePostingRun⟩, atPosting, sameContext, G', lower, upper, ready⟩ := path
  change pc = 0x3652 at atPosting
  change actual = ctx at sameContext
  subst pc
  subst actual
  have upper0 := accountDeltaGas_le old0 high
  have upper1 := accountDeltaGas_le old1 low
  have postGas : c + 52036 + (132 + accountDeltaGas old0 high + accountDeltaGas old1 low) ≤ G' := by omega
  obtain ⟨out, ⟨tail⟩, world, left⟩ :=
    callerDelta_finish R ready eventPaid eventFree guard0 guard1 postGas
  have spent : c + 52036 + (132 + accountDeltaGas old0 high + accountDeltaGas old1 low) = charge := by
    dsimp only [charge]
    omega
  exact ⟨out, G', ⟨Frame.Run.append beforePostingRun tail⟩, world, lower, upper, by rw [left, spent]⟩

end Blanc.Lift.UniswapV4.PoolManager.GasModify
